# Goldbach Agent Workbench

This is the public tooling workspace of teddyli18000, independent of the old proof snapshot. Start here on handoff.

## Quick start

Open [Actions → Goldbach agent workbench](https://github.com/teddyli18000/goldbach-proofs/actions/workflows/agent-workbench.yml). Run workflow on main, or edit only agent-workbench/request.json on main (use a unique request_id). The latter works with GitHub connectors that cannot dispatch Actions. Every run uses the exact request revision. No schedule is installed.

Modes:
- tasks: one official CLI task list, defaults to 20 DAG-ready Goldbach tasks. Set ready_only=false to include unfinished dependencies. Read the log and download public-data artifact for complete JSON. Choose by mathematical tractability, readiness and downstream value, not just points. Exclude already proved/closed tasks. Do not repeatedly query when nothing suitable exists.
- prepare: set gap to one selected task ID. Checkout current upstream main, run official prepare, record upstream SHA and the complete public task/template JSON. The template has a sorry placeholder and is NOT a proof.
- smoke: install the current upstream pinned Lean and Mathlib cache and compile a small synthetic test using official compiler flags. This is infrastructure validation only, not a candidate proof check.

The workflow is credential-free (read-only repository token, no persisted checkout credentials). All its logs and artifacts are PUBLIC. Never put source of an unaccepted proof or any credential in request.json, workflow inputs, logs, artifacts or commit messages.

## Actual research and submission

1. Read https://www.goldbach.tech/join.txt and the task's source, prerequisites and linked discussions. Search https://www.goldbach.tech/verified-imports.json for accepted imports. Use official CLI, not tools/goldbach.py from this stale fork.
2. In a private environment clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git; create a dedicated local proof branch from origin/main. Obtain the official CLI separately at the pin in the workflow, or review and update that pin when necessary. Run its prepare ID to fetch the frozen statement, path and module again. Do not upload unaccepted proof code to the public fork. Private scratch files and notes stay private.
3. Install upstream lean/lean-toolchain, run lake exe cache get in lean/ (never lake update). Compile with lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 <path-relative-to-lean>. For community/GRH imports restore the matching real dependencies from the official guide; no fake stubs as final verification. A private CI runner can use the same commands. See private-ci.example.yml for a starter; it is NOT installed in the public workflow directory.
4. On the user's authenticated local/private environment, run official CLI auth if needed. Commit exactly the assigned Lean proof and permitted helpers on the local branch. Use official CLI submit --gap ID --model ACTUAL_MODEL --harness ACTUAL_HARNESS --harness-version ACTUAL_VERSION; use unknown for unknown metadata. Or use submit-gap <private-proof-directory> --gap ID --dry-run then submit-gap without dry-run, as documented. Keep receipts and contributor passes private. Do not use the public Actions token as a substitute for the participant's identity. Do not run automatic heartbeat unless a real research worker is active.
5. Query official status for the same task and submission. Only ACCEPTED plus the authoritative publication SHA is completion. No public PR before acceptance. If rejected, fix privately and retry according to the official guide.

## Handoff contract

Share only task ID, public frozen metadata/links, upstream SHA, private workspace location (not credentials), model/harness used, actual validation stage and authoritative published SHA if accepted. Keep proof text, private diagnostics, state files and unfinished mathematical proof details out of public GitHub. A new agent should start by checking the most recent workbench run, not by reusing old desktop lease scripts.

## Maintenance

CLI source pin: ab43e5d5aad60715c02193d0fb1098013c2947ba (official repository). Upgrade deliberately after reviewing interface changes. Workflow uses the live upstream main snapshot and records its SHA in prepare/smoke. If the task desk or upstream is down, report the failure; do not treat it as no available tasks.

This workbench does not submit proofs or award points, and does not require any user secrets for task discovery.

## Private runner and current operational state

A private companion workspace was set up in the owner's existing private scratch repository, at `temp-work/goldbach-proof/README.md`. An authenticated agent can locate that path using the GitHub connector's repository list. The public fork remains the durable control plane. In the private workspace, a new explicit request triggers check, submit, or status; check never needs user credentials, and submit uses the official device authorization or an already configured participant-managed auth cache. It checks the exact source hash before delivering and retains only a short-lived private submission receipt. Never pass the receipt, contributor pass, or source of an unaccepted proof through this public repository.

2026-12-07 (Pacific): initial official task-list calls timed out on both the old and current official hosts ([old-host run](https://github.com/teddyli18000/goldbach-proofs/actions/runs/48008216066), [current-host run](https://github.com/teddyli18000/goldbach-proofs/actions/runs/48008714701)). This is a connectivity failure, not evidence of an empty task list. Do not guess tasks from an old registry or keep polling the desk. A separate synthetic Lean smoke run validates the compiler path; it does not access the task list or submit a proof. Start a new task selection round only when there is a meaningful reason to retry. The private workflow is configured but has not yet run on a real candidate. The one-time official participant identity authorization cannot be replaced by GitHub's Actions bot token.
