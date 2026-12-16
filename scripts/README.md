# Scripts

These scripts compute the numbers that the paper attributes to them:

| Script | Numbers in the paper |
|---|---|
| `v2_threshold_p1.py` | Remark 8.3 (`rem:galactic`): the threshold of Part I's parameter tests at the example template, and the constants in the proof of Lemma A.3 |
| `v3_threshold.py` | Remark 12.5 (`rem:g-galactic`) and Appendix H: the thresholds of Part II's explicit conditions, and the cost of the group action |
| `v3_instance.py` | Appendix F: the identities, inequalities and operation counts behind Lemma F.22 (`lem:gi-cost`) |

They need only Python 3 and its standard library. Run each one with `python3 -I <script>`. It prints to standard output, and the `.out` file next to it is that output. `v3_instance.py` also writes its own `.out` file next to itself, with the same content. `v2_threshold_p1.py` takes a few minutes; the other two take seconds.

Two points do not affect any printed number:

- Above the first threshold, `v3_threshold.py` scans only the sufficient condition for (C1). So on the three ranges where (C1) fails again, its output shows only that the sufficient condition fails there. The failures themselves were certified independently.
- In `v3_instance.py`, one normalisation term is evaluated at the smallest size rather than bounded for all sizes, and the normalisation term of the evaluation algorithm is left out. Both are far below the dominant term, and the totals at the printed precision are unchanged.
