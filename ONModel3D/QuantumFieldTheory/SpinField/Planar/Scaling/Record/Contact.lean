module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Probe

/-! A criterion for the relative powers through two independent
ordinary bridges. The one-bridge hypothesis is on actual weakened
free boxes. If contact occurs, one common flat sequence violates
either the late-return estimate or the reverse-pair estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian
open IntegerCharge.Growth.History (State)

/-- All finite-volume tests and all contractions in the obstruction
refer to one free state at the susceptibility threshold. -/
theorem dirac_obstruction {ν : State} {B : ℕ} {K p A : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (ht : Current.BoundedTwist) (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) :
    (∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Dirac ν u) ↔
    ∃ (V : Annulus) (d : ℝ) (u : ℕ → ℕ) (M : ℝ),
      20 ≤ V.a * 2^V.L ∧ 0 < d ∧ InteriorMass ν V d ∧
      0 < M ∧ Flat ν u M ∧ Concentrated ν u ∧ (¬ Late ν V u ∨ ¬ Saving ν V u) := by
  constructor
  · obtain ⟨ε,he,h⟩ := gap_of_twist hν hp.le hA hg ht
    exact fun hu => obstruction_of_gap hν hp hA hg he h hB hK hh ((dirac_iff hν).mp hu)
  rintro ⟨V,d,u,M,_,_,_,_,_,h,_⟩
  exact ⟨u,h.increasing.tendsto_atTop,h.limit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
