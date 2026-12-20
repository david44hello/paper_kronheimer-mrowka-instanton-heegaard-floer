# Lake Comparator configuration

This folder holds the statement-only `Challenge.lean` target, `comparator.json`, and `lakefile.toml` for checking the Lean formalization of the paper with `lake comparator` (standard, `--paranoid`, and standalone NanoDa 0.4.32).

Copy `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` into a clean working copy of `lean/` and run:

```bash
lake comparator
lake comparator --paranoid
```

To run against standalone NanoDa 0.4.32, configure `external_kernels` in the comparator run configuration with `"nanoda"` pointing to the standalone `nanoda_bin` 0.4.32 binary and `enable_nanoda` omitted or `false`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
