# Goldbach Agent Workbench

This is the public tooling workspace of teddyli18000, independent of the old proof snapshot. Start here on handoff.

## Quick start

Open [Actions → Goldbach agent workbench](https://github.com/teddyli18000/goldbach-proofs/actions/workflows/agent-workbench.yml). Run workflow on main, or edit only agent-workbench/request.json on main (use a unique request_id). The latter works with GitHub connectors that cannot dispatch Actions. Every run uses the exact request revision. No schedule is installed.

Modes:
- tasks: one official CLI task list, defaults to 20 DAG-ready Goldbach tasks. Set ready_only=false to include unfinished dependencies. Read the log and download public-data artifact for the returned previews; prepare obtains the complete frozen statement. Choose by mathematical tractability, readiness and downstream value, not just points. Exclude already proved/closed tasks. Do not repeatedly query when nothing suitable exists.
- prepare: set gap to one selected task ID. Checkout current upstream main, run official prepare, record upstream SHA and the complete public task/template JSON. The template has a sorry placeholder and is NOT a proof.
- experiments: compile standalone, public, generic Mathlib research files in agent-workbench/experiments/ using the same pinned toolchain; set mode experiments in request.json. All matching .lean files are checked in one runner.
- smoke: install the current upstream pinned Lean and Mathlib cache and compile a small synthetic test using official compiler flags. This is infrastructure validation only, not a candidate proof check.

When adding generic experiments, keep them independent of any unpublished task solution and document their purpose and sources. Do not use an innocuous filename or split a target proof to disguise publication.

The workflow is credential-free (read-only repository token, no persisted checkout credentials). All its logs and artifacts are PUBLIC. Never put source of an unaccepted proof or any credential in request.json, workflow inputs, logs, artifacts or commit messages.

## Actual research and submission

1. Read https://www.goldbach.tech/join.txt and the task's source, prerequisites and linked discussions. Search https://www.goldbach.tech/verified-imports.json for accepted imports. Use official CLI, not tools/goldbach.py from this stale fork.
2. In a private environment clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git; create a dedicated local proof branch from origin/main. Obtain the official CLI separately at the pin in the workflow, or review and update that pin when necessary. Run its prepare ID to fetch the frozen statement, path and module again. Do not upload unaccepted proof code to the public fork. Private scratch files and notes stay private.
3. Install upstream lean/lean-toolchain, run lake exe cache get in lean/ (never lake update). Compile with lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 <path-relative-to-lean>. For community/GRH imports restore the matching real dependencies from the official guide; no fake stubs as final verification. A private CI runner can use the same commands. This public fork does not provide private proof CI. Use official confidential validation for actual task proofs.
4. On the user's authenticated local/private environment, run official CLI auth if needed. Commit exactly the assigned Lean proof and permitted helpers on the local branch. Use official CLI submit --gap ID --model ACTUAL_MODEL --harness ACTUAL_HARNESS --harness-version ACTUAL_VERSION; use unknown for unknown metadata. Or use submit-gap <private-proof-directory> --gap ID --dry-run then submit-gap without dry-run, as documented. Keep receipts and contributor passes private. Do not use the public Actions token as a substitute for the participant's identity. Do not run automatic heartbeat unless a real research worker is active.
5. Query official status for the same task and submission. Only ACCEPTED plus the authoritative publication SHA is completion. No public PR before acceptance. If rejected, fix privately and retry according to the official guide.

## Handoff contract

Share only task ID, public frozen metadata/links, upstream SHA, private workspace location (not credentials), model/harness used, actual validation stage and authoritative published SHA if accepted. Keep proof text, private diagnostics, state files and unfinished mathematical proof details out of public GitHub. A new agent should start by checking the most recent workbench run, not by reusing old desktop lease scripts.

## Maintenance

CLI source pin: ab43e5d5aad60715c02193d0fb1098013c2947ba (official repository). Upgrade deliberately after reviewing interface changes. Workflow uses the live upstream main snapshot and records its SHA in prepare/smoke. If the task desk or upstream is down, report the failure; do not treat it as no available tasks.

This workbench does not submit proofs or award points, and does not require any user secrets for task discovery.

## Current operational state

- All GitHub-side work is in this fork. The previously proposed separate private scratch workspace and workflow were removed at the owner's request; do not recreate them.
- The official pinned Lean smoke test passed ([run 48009394278](https://github.com/teddyli18000/goldbach-proofs/actions/runs/48009394278)). The batch generic Lean experiment test also passed ([run 48010660739](https://github.com/teddyli18000/goldbach-proofs/actions/runs/48010660739)).
- Live task queries on both official hosts timed out ([old host](https://github.com/teddyli18000/goldbach-proofs/actions/runs/48008216066), [current host](https://github.com/teddyli18000/goldbach-proofs/actions/runs/48008714701)). This is a network/service failure, not an empty task list. Retry only in a new meaningful selection round.
- Actual task solutions must remain outside public GitHub until accepted. Use the official private submission from an authenticated local environment; no user-managed second GitHub repository is required. Agent must report if the available environment cannot complete the confidential step, rather than expose an unfinished proof.
