# Regression checks

[Proof map](../README.md) · [Requirements](../../REQUIREMENTS.md)

[Overlap](Overlap.lean) checks that a common positive multiplier cancels from normalized shares and their centre when the options, states and observation stay fixed. Its exports are `Overlap.commonFactor_odds` and `Overlap.commonFactor_centre`. Run the [project build](../README.md#verify-the-chains) to include them.

Removing outcomes changes the set. See [direct consequences](../PREMISES.md#direct-consequences) for the separate calculation.

[Prediction.untested](Prediction.lean) checks what a record alone can guarantee about an unobserved test when every completion of the record is allowed. It applies to arbitrary tests and outcomes. See [the scope of the bare-wave result](../Chains/BareWave.md#what-a-future-observation-could-change) for the physical distinction.
