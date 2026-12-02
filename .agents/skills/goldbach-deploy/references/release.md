# 发布与回滚

## 选择发布文件

| 发布内容 | 来源与目的地 | 核验 |
| --- | --- | --- |
| 网站模板、静态资源和 Python 模块 | `deploy/` 下匹配 `deploy/publish_site.py` 的 `RUNTIME` 的运行文件（`*.html/js/css/png/svg`、`join.txt`/`join-zh.txt`、`china-apnic.txt`、`model-aliases.json`，以及 `server`、`desk`、`reductions`、`presence`、`landau`、`github_identity`、`zhihu_oauth`、`sponsors`、`ban_actor`、`qr` 十个 `.py`）→ `/opt/goldbach-web/` | 主入口和子路径入口都能加载相关页面、样式、脚本与图片 |
| 研究任务 | `research/gaps.json`、`research/problems.json` → `/opt/goldbach-catalogues/<sha>/`，由 `deploy/publish_catalogue.py` 切换 `current` 链接并重启 `goldbach-web` | 核对 health 的 `catalogue_revision`、受影响问题的任务 ID、命题和公开状态 |
| Jenkins、Lean 和 checker | `deploy/jenkins/`、`lean/`、`tools/` 中的 Git 文件 | 查看目标提交对应的 GitHub Check 与 Jenkins 构建结果 |
| nginx 及 systemd | 逐项对照 `deploy/nginx/`、`deploy/goldbach-web.service` 与对应 drop-in | 代理配置先过 `nginx -t`，服务单元变更先执行 `systemctl daemon-reload` |

在仓库查看 `git status --short`、`git diff --check` 和目标提交差异。只暂存本次文件，用 `git diff --cached --name-status` 核对范围。网站改动的完整检查是 `bash deploy/jenkins/check-site.sh`（需要 Pillow；它先 `python3 -m compileall -q deploy`、对 `deploy/*.js` 运行 `node --check`，再跑 `deploy.test_*` 和 `deploy/jenkins` 下的测试），对应 `.github/workflows/site-release.yml`。研究目录改动的完整检查是 `python3 -B research/build_catalogue.py` 加 `python3 -B -m unittest research.test_route_sources research.test_catalogue deploy.test_landau deploy.test_publish_catalogue tools.migrations.test_catalogue_crosswalk`，对应 `.github/workflows/catalogue.yml`；该工作流还用固定版本 Lean 逐条 elaborate 全部已发布命题。只改认证时仍可单独运行 `python -B -m unittest deploy.test_zhihu deploy.test_github_identity`。Lean 类型检查以本次目标提交对应的 `Goldbach CI / catalogue release` 结果为准。验证生成的命题通过类型检查与证明已获得权威核验是不同结果。

## CI 通过后发布网站

确认合并到 `main` 的确切 SHA 已通过 `Goldbach CI / site release`。需要立即上线时，由网站服务器维护者执行 `sudo systemctl start goldbach-site-release.service`，再用 `sudo journalctl -u goldbach-site-release.service -n 30 --no-pager` 核对发布 SHA、等待项或错误。定时器仍会自动运行。服务按合并顺序核验每个版本，记录回滚快照并重启网站。安装、队列排障和恢复步骤见[网站自动发布](../../../../deploy/site-release.md)。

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
