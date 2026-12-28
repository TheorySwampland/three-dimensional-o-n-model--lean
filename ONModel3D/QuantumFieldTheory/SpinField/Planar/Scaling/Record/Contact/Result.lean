module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Critical

/-! Lattice contact criterion at the critical temperature. In the
obstruction, both the scale and the normalization are common to
the packing, the charge limit and the two marked tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Axis
open IntegerCharge.Growth.History (State)

variable {ν : State} {B : ℕ} {K p A ε : ℝ}

/-- If the strict powers fail, at least one of two marked estimates
must fail on a flat sequence carrying a contact limit. -/
theorem obstruction_of_gap (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hε : 0 < ε) (hgap : ∀ᶠ j in atTop, ε ≤ Charge.gap ν (2^j))
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) (hn : ¬ Bounds ν) :
    ∃ (V : Annulus) (d : ℝ) (u : ℕ → ℕ) (M : ℝ),
      20 ≤ V.a * 2^V.L ∧ 0 < d ∧ InteriorMass ν V d ∧
      0 < M ∧ Flat ν u M ∧ Concentrated ν u ∧ (¬ Late ν V u ∨ ¬ Saving ν V u) := by
  obtain ⟨V,d,hm,hd,hc,hr⟩ := bridge_of_gap hν hε hgap hB hK hh
  obtain ⟨u,M,hM,hf,hs,he⟩ := obstruction hν hp hA hg hm hK hr hd hc hn
  exact ⟨V,d,u,M,hm,hd,hc,hM,hf,hs,he⟩

/-- The tests are required only at annuli supporting an interior
meeting and only along flat subsequences converging to contact. -/
theorem bounds_of_gap (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hε : 0 < ε) (hgap : ∀ᶠ j in atTop, ε ≤ Charge.gap ν (2^j))
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K)
    (ht : ∀ V : Annulus, 20 ≤ V.a * 2^V.L → ∀ d > 0, InteriorMass ν V d →
      ∀ u M, 0 < M → Flat ν u M → Concentrated ν u → Late ν V u ∧ Saving ν V u) :
    Bounds ν := by
  obtain ⟨V,d,hm,hd,hc,hr⟩ := bridge_of_gap hν hε hgap hB hK hh
  exact bounds hν hp hA hg hm hK hr hd hc (ht V hm d hd hc)

theorem bounds_of_twist (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hw : Current.BoundedTwist) (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K)
    (ht : ∀ V : Annulus, 20 ≤ V.a * 2^V.L → ∀ d > 0, InteriorMass ν V d →
      ∀ u M, 0 < M → Flat ν u M → Concentrated ν u → Late ν V u ∧ Saving ν V u) :
    Bounds ν := by
  obtain ⟨ε,he,h⟩ := gap_of_twist hν hp.le hA hg hw
  exact bounds_of_gap hν hp hA hg he h hB hK hh ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
