---
name: goldbach-deploy
description: Deploy or update the Goldbach Open Conjecture Platform, preview on the staging site, verify the deployed version, or roll back a release. Use for website and task-catalogue updates, Jenkins, GitHub App or webhook changes, and service or nginx configuration updates. Read the deployment plan without changing production when asked only for advice.
---

# Goldbach 项目部署

日常网站更新经有发布权限的维护者合并 PR 到 `main` 后，CI 服务器（`114.55.113.128`）上的 Jenkins 核验确切提交，GitHub App 回写 `Goldbach CI / site release`，网站服务器的定时器检查结果并发布。发布权限由服务器按 GitHub 数字用户 ID 核对：合并人必须是仓库所有者，或网站服务器 `GOLDBACH_SITE_RELEASE_MERGER_IDS` 名单里的账号，合并前按 [发布与回滚](references/release.md) 核对。未授权的账号合并后，发布器每轮都报错退出，队列头停在该提交，其后的发布全部被堵住。开发者用自己的 GitHub 账号开 PR。用公开健康接口的 `site_revision` 核对线上实际版本。[自动发布、安装与故障处理](../../../deploy/site-release.md)

从仓库根目录运行命令。部署步骤和按变更类型选择的检查见 [发布与回滚](references/release.md)。服务配置、依赖、凭据文件位置和双入口架构见仓库的 [部署文档](../../../deploy/README.md)。

- **预发布（staging）**：把要预览的提交推到仓库的 `staging` 分支，网站服务器每 60 秒自动发布到隔离的预发布站 <https://www.goldbach.tech/staging/>（HTTP 基本认证，不需要 CI、PR 或合并授权）。发布状态见 `/staging/release-status`；健康或冒烟检查失败时自动回滚，该提交在分支前进前不再重试。预发布只用于预览，正式上线仍走 `main` 的 CI 发布流程。
- **网站更新**：在 PR 里列出可见效果和测试。新增 JS、CSS 或图片要检查应用资源路由和两种入口下的路径。上线后确认提交对应的 CI 通过、健康接口显示预期版本，并实际打开页面。
- **任务清单**：对照 `research/gaps.json` 和 `research/problems.json`，确认新增 ID 唯一，已发布命题及其哈希按预期保留。目录由服务器定时器按 main 第一父链自动发布（`goldbach-catalogue.timer`，约 5 分钟，见[研究清单自动发布](../../../deploy/catalogue-release.md)）：先核验确切提交的 `Goldbach CI / catalogue release`，等待轮询后逐个核对受影响研究台的公开任务和 health 的 `catalogue_revision`。不要手动把清单拷到 `/opt/goldbach-web/`；只有首次启用或自动发布器未运行时才按该文档的初始化步骤处理。
- **工作流、代理或凭据**：Jenkins 流水线和控制服务使用 `deploy/jenkins/` 的配置。生产 Jenkins 控制器在 CI 服务器的 `127.0.0.1:18080`（容器 `goldbach-ci-staging-jenkins-1`）：`goldbach-ci-webhook.service` 接收 GitHub 事件，`goldbach-ci-staging-dispatch.service` 派发任务，`goldbach-ci-staging-checks.service` 回写 GitHub Check；`8080` 上的 `goldbach-ci-jenkins-1` 已空置，不要去那里找任务或队列。nginx 改动仅涉及项目专属虚拟主机或子路径，配置通过 `nginx -t` 后平滑重载。systemd 单元或 drop-in 修改后执行 `daemon-reload`。现有业务、生产数据库和站点凭据都在发布文件清单之外。
- **GitHub 出口**：网站服务器上的发布器经本机 mihomo 代理（`127.0.0.1:7890`）访问 `github.com`，GitHub REST API 直连；订阅在 `/etc/mihomo/subscription.url`，由 `goldbach-mihomo-refresh.timer` 每天刷新。发布器日志出现连接或握手超时时先查代理，详见 [发布与回滚](references/release.md)。

使用开发者自己的授权账号与服务器权限。只有获准更新生产时才运行生产命令。凭据通过 systemd 或各自的凭据存储提供。Git、提交描述、日志、截图和命令输出只记录必要的版本与验证结果。部署完成时给出提交 SHA、实际更新文件、线上验证结果和适用的回滚备份位置。
