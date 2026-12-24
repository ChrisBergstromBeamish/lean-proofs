# Shared definitions

[Proof map](../README.md) · [Requirements](../../REQUIREMENTS.md)

[FrameDomain](FrameDomain.lean) gives each participant an event on a bounded slice and a point of the linked internal quotient. Each event has three spatial directions and one time direction. The internal point has charge, spin and colour directions of dimensions 1, 3 and 8. A caller supplies the permitted subset of the joint state space. The map `place` reads one participant's event.

The two reviewed versions have identical definitions and proofs with different Mathlib imports. All four chains share the full-import version. The [source geometry](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/GeometryPremise.lean) provides the linked returns. Review every caller after changing the shared domain.
