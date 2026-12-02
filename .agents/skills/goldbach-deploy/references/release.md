# 发布与回滚

## 选择发布文件

| 发布内容 | 来源与目的地 | 核验 |
| --- | --- | --- |
| 网站模板、静态资源和 Python 模块 | `deploy/` 下需要发布的运行文件 → `/opt/goldbach-web/` | 主入口和子路径入口都能加载相关页面、样式、脚本与图片 |
| 研究任务 | `research/gaps.json`、`research/problems.json` → `/opt/goldbach-catalogues/<sha>/`，由 `deploy/publish_catalogue.py` 切换 `current` 链接并重启 `goldbach-web` | 核对 health 的 `catalogue_revision`、受影响问题的任务 ID、命题和公开状态 |
| Jenkins、Lean 和 checker | `deploy/jenkins/`、`lean/`、`tools/` 中的 Git 文件 | 查看目标提交对应的 GitHub Check 与 Jenkins 构建结果 |
| nginx 及 systemd | 逐项对照 `deploy/nginx/`、`deploy/goldbach-web.service` 与对应 drop-in | 代理配置先过 `nginx -t`，服务单元变更先执行 `systemctl daemon-reload` |

在仓库查看 `git status --short`、`git diff --check` 和目标提交差异。只暂存本次文件，用 `git diff --cached --name-status` 核对范围。网站改动的完整检查是 `bash deploy/jenkins/check-site.sh`（需要 Pillow；它先 `python3 -m compileall -q deploy`、对 `deploy/*.js` 运行 `node --check`，再跑 `deploy.test_*` 和 `deploy/jenkins` 下的测试），由 CI 服务器的 Jenkins 任务 `goldbach-site-revision` 在确切提交上执行并回写 `Goldbach CI / site release`；PR 上由 `goldbach-isolated-site` 回写 `Goldbach CI / website PR`。研究目录改动的完整检查是 `python3 -B research/build_catalogue.py` 加 `python3 -B -m unittest research.test_route_sources research.test_catalogue deploy.test_landau deploy.test_publish_catalogue tools.migrations.test_catalogue_crosswalk`，由 Jenkins 任务 `goldbach-isolated-catalogue` 在隔离沙箱里执行并回写 `Goldbach CI / catalogue release`，其中用固定版本 Lean 核验全部已发布命题。仓库里唯一保留的 GitHub Actions 是 `.github/workflows/legacy-namespace.yml`（检查 `no-legacy-namespace`），它只拦 `PEqualNP.` 旧命名空间，不参与发布。只改认证时仍可单独运行 `python -B -m unittest deploy.test_zhihu deploy.test_github_identity`。Lean 类型检查以本次目标提交对应的 `Goldbach CI / catalogue release` 结果为准。验证生成的命题通过类型检查与证明已获得权威核验是不同结果。

## 合并前核对发布授权

发布器按 GitHub 数字用户 ID 核对合并人。网站发布的名单在网站服务器 `goldbach-site-release.service` 的 drop-in（`GOLDBACH_SITE_RELEASE_MERGER_IDS`），任务清单的名单在 `goldbach-catalogue.service` 的 drop-in（`GOLDBACH_CATALOGUE_MERGER_IDS`），两份名单互相独立，仓库所有者始终有权。运行文件的改动由未列入名单的账号合并后，网站发布器每轮都抛出 `PR #N requires an authorized website publisher` 并失败退出，队列头停在该提交，其后的发布全部被堵住。任务清单发布器按自己的名单同样核对，抛出 `Catalogue PR requires an authorized research task publisher`。

```sh
gh api user/<合并人登录名> --jq .id                                   # 本地核对数字 ID
ssh <网站服务器> 'systemctl show goldbach-site-release.service -p Environment'
ssh <网站服务器> 'systemctl show goldbach-catalogue.service -p Environment'
```

新增或撤销授权由服务器维护者按 [网站自动发布](../../../../deploy/site-release.md) 修改 drop-in 并执行 `systemctl daemon-reload`，改前先备份原文件。协作者还需要仓库的合并权限。仓库里的 `write` 权限只允许合并 PR，不会让发布器放行。任务清单发布器另外认可导入登记器对 `automation/proof-imports-*` 分支的自动合并（`GOLDBACH_CATALOGUE_AUTOMATION_ID`），这类 PR 不需要人工合并授权。

## 预发布（staging）

`staging` 分支的分支头由网站服务器每 60 秒自动发布到隔离的预发布站，不需要 CI、PR 或合并授权。

```sh
git push origin <分支>:staging
curl -fsS -u <账号>:<密码> https://www.goldbach.tech/staging/release-status   # state、live_sha、error
```

- 预览地址 <https://www.goldbach.tech/staging/>（HTTP 基本认证），健康接口 `/staging/health`。
- 发布内容是 `deploy/` 下的运行文件（范围与 `deploy/publish_site.py` 的 `RUNTIME` 相同）加 `research/gaps.json`、`research/problems.json`。
- 健康或冒烟检查失败时自动回滚到上一版，该提交记入 `failed_sha`，分支前进前不再重试。
- 预发布站与生产隔离，读不到生产的运行目录、发布库和凭据。它只用于预览，不能替代 `main` 的 CI 发布流程。

## 更新正在运行的网站（仅限服务器维护者，发布器不可用时）

本节是发布器不可用时的手工兜底，只供服务器维护者使用。日常上线走 PR、合并到 `main`、`Goldbach CI / site release` 和服务器定时器发布；Agent 不得按本节手工改动线上文件，见仓库 [AGENTS.md](../../../../AGENTS.md) 的"上线必须走 CI 发布流程"。手工更新后线上文件可能与 Git 版本不一致，发布器会阻塞后续发布（`Live file differs from both Git versions`），由维护者按 [网站自动发布](../../../../deploy/site-release.md) 核对现场并恢复一致。

从已授权的入口登录服务器。先核对服务的运行目录、当前版本和实际文件。按提交 SHA 获取发布文件，避免从浏览器下载或从工作区复制其他未提交内容。服务器直连 GitHub 失败时，可从受信本地仓库导出包含目标提交及所需历史的 Git bundle，通过已授权的 SSH 连接传输后在服务器核对提交 SHA。共享工作副本分叉时保留它，使用单独的发布工作副本。

下面的 Linux 示例只发布 `site.css`。替换示例 SHA。多文件更新时先备份所有将被替换的文件，记录本次新增文件，准备好整组新文件后再切换。服务模块、任务清单、系统配置分别处理。

```sh
set -eu
release='<reviewed-commit-sha>'
app=/opt/goldbach-web
backup=$(mktemp -d)
git cat-file -e "${release}^{commit}"
git show "${release}:deploy/site.css" > "$backup/site.css.new"
cp -p "$app/site.css" "$backup/site.css"
install -m 0644 "$backup/site.css.new" "$app/site.css.next"
mv "$app/site.css.next" "$app/site.css"
cmp "$app/site.css" "$backup/site.css.new"
printf 'Rollback backup: %s\n' "$backup"
```

静态资源由应用按请求读取。Python 模块、地区数据或凭据更新后，重启 `goldbach-web` 并检查 `systemctl is-active goldbach-web`。任务清单由目录发布器切换 `/opt/goldbach-catalogues/current` 后自行重启服务，不需要手动重启。仅在代理配置发生变化且 `nginx -t` 通过时运行 `systemctl reload nginx`。备份权限保持私有。生产 SQLite、OAuth 会话、管理员记录、证书私钥、签名密钥与统计密钥由运维独立管理。需要迁移数据时使用 SQLite 一致性备份并考虑写入窗口及数据库兼容性。

## 公网验收

```sh
curl -fsS --retry 5 --retry-delay 1 https://www.goldbach.tech/health
curl -fsS --retry 5 --retry-delay 1 https://www.movan.tech/goldbach/health
curl -fsS https://www.goldbach.tech/api/overview -o /dev/null
curl -fsS https://www.movan.tech/goldbach/api/overview -o /dev/null
```

再检查这次变更的可见效果。页面用浏览器打开中英文入口及适用分站。任务台对照主站 `/api/catalogue-status` 和分站 `/problems/<slug>/api/catalogue-status` 返回的任务；目录变更时 health 的 `catalogue_revision` 应等于本次目录提交。更换讨论群时对照图片中的截止日期、两种入口的图片以及浮窗是否能展开。OAuth 用已登记的主域名，通过授权测试账号或隔离数据核对权限。裁决回传以确切提交的 `Goldbach CI / formal Lean verdict` 和任务台公开记录为准。

## 回滚

如果验证失败，保留必要的非敏感错误信息。把本次备份的文件逐个恢复到原位，并按改动类型重启项目服务或验证后重载 nginx。只在已确认没有调用方时移除本次新增的资源。再次运行公网验收。服务文件回滚和 Git 回滚分别处理，已发布的修正使用新的 revert 或修复提交。生产 SQLite 有新写入时，恢复旧数据库前先确认数据影响和恢复方案。

## 网站服务器的 GitHub 出口

网站服务器直连 `github.com`（git over HTTPS）时通时不通。发布器访问 GitHub 的方式：

- **代理**：本机 mihomo（`mihomo.service`，配置在 `/etc/mihomo/`），混合端口 `127.0.0.1:7890`。订阅地址在 `/etc/mihomo/subscription.url`（0600）。`goldbach-mihomo-refresh.timer` 每天 04:30 运行 `/usr/local/sbin/goldbach-mihomo-refresh.py`：下载订阅、转换、`mihomo -t` 校验、备份到 `config.yaml.prev`、重启 mihomo，并验证经代理能访问 `github.com`；验证失败会恢复旧配置。
- **发布器**：`goldbach-site-release`、`goldbach-catalogue`、`goldbach-site-staging` 各有一个 `proxy.conf` drop-in。git 流量（`github.com`）走代理；`api.github.com`、站点域名和回环地址直连，因为代理出口 IP 会被 `api.github.com` 限流（403）。
- **取提交顺序**：网站发布器先查 `main` 的 SHA；`/opt/goldbach-site-releases/git` 里没有时从本机 `/opt/goldbach-catalogues/git` 取，本机也没有才从 GitHub 取。直接推 `main` 之后，任务清单发布器还没拉到新提交时，网站发布器必须走 GitHub。
- 网站应用 `goldbach-web.service` 本身不经过代理，它的 GitHub 调用仍直连。

核对代理和更换订阅：

```sh
curl -sS -x http://127.0.0.1:7890 -o /dev/null -w '%{http_code} %{time_total}s\n' https://github.com
systemctl status mihomo.service
cp -p /etc/mihomo/subscription.url /etc/mihomo/subscription.url.prev-$(date -u +%Y%m%dT%H%M%SZ)
printf '%s\n' '<新订阅链接>' > /etc/mihomo/subscription.url && chmod 0600 /etc/mihomo/subscription.url
/usr/bin/python3 -B /usr/local/sbin/goldbach-mihomo-refresh.py
```

订阅链接是凭据，不要写进仓库、提交说明、日志或截图。

## 排障

发布队列按 `main` 第一父链从检查点逐个提交处理：没有运行文件改动的提交只推进检查点（例如证明合并器直接推送的 `Verify L-…` 提交），有改动的提交必须通过合并授权和 `Goldbach CI / site release` 核验。遇到阻塞先看队列头：

```sh
# 网站服务器
journalctl -u goldbach-site-release.service -n 50 --no-pager
cat /opt/goldbach-site-releases/checkpoint
curl -fsS https://www.goldbach.tech/health        # site_revision、catalogue_revision
journalctl -u goldbach-catalogue.service -n 50 --no-pager

# CI 服务器
journalctl -u goldbach-ci-webhook.service -n 50 --no-pager           # 接收 GitHub 事件
journalctl -u goldbach-ci-staging-dispatch.service -n 50 --no-pager  # 派发到 Jenkins
journalctl -u goldbach-ci-staging-checks.service -n 50 --no-pager    # 回写 GitHub Check
```

| 现象 | 原因 | 处理 |
| --- | --- | --- |
| `PR #N requires an authorized website publisher` | 合并人不在网站发布名单 | 维护者核对合并人 ID，更新 drop-in 后 `daemon-reload` |
| `Catalogue PR requires an authorized research task publisher` | 合并人不在任务清单发布名单 | 同上，改 `goldbach-catalogue.service` 的 drop-in |
| `Website changes at <sha> require a merged PR` | 运行文件改动不是经 PR 合并的提交 | 维护者核对并处理队列头；新改动一律走 PR |
| `Live file differs from both Git versions: <文件>` | 线上文件被手工改过 | 保留现场，按网站自动发布文档核对并恢复一致 |
| `Waiting for successful website verification for <sha>` | 该提交的 `Goldbach CI / site release` 还没成功 | 等待定时器重试；查 CI 服务器日志和该提交的 Check |
| `Failed to connect to github.com port 443`、`URLError: The handshake operation timed out` | 网站服务器到 GitHub 的出口不通，发布器没拉到新提交 | 核对 mihomo 代理和发布器的 `proxy.conf`；定时器会重试 |

网站发布器每 3 分钟重试一次，任务清单发布器每 5 分钟一次。授权、合并方式和线上文件差异这三类不会自行恢复，必须由维护者处理；CI 未完成和出口问题在条件恢复后会自动追上。只读排查不会影响线上。
