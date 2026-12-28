module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Physical

/-! The dipole test used to read the thermal unit already supplies a
conformal magnetic kernel. Transfer it back to the original probe
before choosing a joint normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction Scaling Scaling.Collision
open NonGaussian Scaling.Uniqueness MeasureTheory Filter
open QFTInfra.Field.CorrelationFunction

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber} {Q : FieldLaw 2}

/-- Only one realization is used. Its radial normalization is an
arbitrary positive real and cancels in the inversion identity. -/
theorem patch_of_recovery (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : Thermal.Bond.Recovers ν hS p) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ Δ, Scales Q Δ ∧ Patch Q Δ := by
  obtain ⟨Δ, e, hd⟩ := h.detected hν hp hQ
  refine ⟨Δ, h.scales hν hp hQ hd, ?_⟩
  obtain ⟨_, _, ⟨d⟩, _⟩ := hd
  apply (Patch.of_conformal d.moments d.separated d.conformal).multiple
  exact IsPositiveMultiple.symm ⟨d.unit, rfl⟩

theorem recovered_iff (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : Thermal.Bond.Recovers ν hS p) :
    (∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ) ↔
      ∃ η, clusterLaws ν S p = {η} := by
  rw [criterion hν hS p hp]
  refine and_iff_left ?_
  obtain ⟨η, hη⟩ := (full_limit_iff ν S hν hS p hp).2.1
  obtain ⟨Δ, hs, hk⟩ := patch_of_recovery hν hp h hη
  exact ⟨η, Δ, cluster_competes hν hS hp hη, hs, hk⟩

/-- Selection upgrades the same recovery data to the full magnetic
statement, normalized separately on each real component. -/
theorem of_selection (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : SelectionInput ν S p hS F) :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ :=
  (recovered_iff hν hp h.thermal.bond).mpr (h.singleton hν hp p hp)

theorem measured_of_selection (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : SelectionInput ν S p hS F) {q : RealTest} (hq : q ≠ 0)
    {a : ℕ → Spacing} (ha : Vanishing a) :
    Lattice.Vanishes (fun j => law ν S (probeUnit ν S q) (a j)) q :=
  ((measured_iff hν hS hq ha).mp (of_selection hν hp h)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
