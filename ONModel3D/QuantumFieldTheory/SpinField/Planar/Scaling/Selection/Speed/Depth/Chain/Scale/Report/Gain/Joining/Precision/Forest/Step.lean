module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At one mark the cut scalar and the settled part of the
conditional product finish the branch. The uncut term retains the
actual mismatch factors outside the next inner ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

variable {α Ω : Type*} [MeasurableSpace Ω] {L : Layout α Ω}
    {μ : Measure Ω} {U V W : Set α} {X Y Z : Ω → ℝ} {a b c d : ℝ}

/-- An exterior inequality suffices. The residual in the second term
is a normalized product supported in the gap. A first mark takes the
empty product and continues directly with the children. -/
structure Step (L : Layout α Ω) (μ : Measure Ω) (U V : Set α) (X Y : Ω → ℝ)
    (a d : ℝ) : Prop where
  test : L.test U X
  nonneg : 0 ≤ a
  rate : 0 ≤ d
  split : ∃ W : Set α, ∃ Z, Disjoint W V ∧ W ∪ V ⊆ U ∧ Residue L W Z ∧
    ∀ {S H r}, Disjoint U S → L.test S H → 0 ≤ r → Allow L μ U H r →
      value μ (H*X) ≤ a*r + d*value μ (H*Z*Y)

theorem Step.bound (h : Step L μ U V X Y a d) (hy : Bound L μ V Y b) :
    Bound L μ U X (a+d*b) := by
  refine ⟨add_nonneg h.nonneg (mul_nonneg h.rate hy.nonneg),h.test,?_⟩
  obtain ⟨T,R,ht,hu,hr,hstep⟩ := h.split
  intro S H r hs hh hr₀ he
  have hy' := ((Bound.residue hr).mul hy ht).enlarge hu
  have h₁ := hy'.apply hs hh hr₀ he
  rw [← mul_assoc,one_mul] at h₁
  rw [add_mul,mul_assoc d]
  exact (hstep hs hh hr₀ he).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ h.rate))

theorem step_of_cut (hx : L.test U X) (hZ : Residue L W Z) (hd : Disjoint W V)
    (hw : W ∪ V ⊆ U) {A : Ω → ℝ} (ha : Bound L μ U A a) (hc : 0 ≤ c) (he : 0 ≤ d)
    (h : ∀ {S H}, Disjoint U S → L.test S H →
      value μ (H*X) ≤ value μ (H*A) + c*value μ H + d*value μ (H*Z*Y)) :
    Step L μ U V X Y (a+c) d := by
  refine ⟨hx,add_nonneg ha.nonneg hc,he,W,Z,hd,hw,hZ,?_⟩
  intro S H r hs hh hr hf
  rw [add_mul]
  exact (h hs hh).trans (add_le_add (add_le_add (ha.apply hs hh hr hf)
    (mul_le_mul_of_nonneg_left (Allow.empty hf) hc)) le_rfl)

theorem first_step (hx : L.test U X) (hv : V ⊆ U)
    {A : Ω → ℝ} (ha : Bound L μ U A a)
    (h : ∀ {S H}, Disjoint U S → L.test S H →
      value μ (H*X) ≤ value μ (H*A) + value μ (H*Y)) :
    Step L μ U V X Y a 1 := by
  refine ⟨hx,ha.nonneg,zero_le_one,∅,1,empty_disjoint _,by simpa using hv,.unit _,?_⟩
  intro S H r hs hh hr hf
  rw [mul_one,one_mul]
  exact (h hs hh).trans (add_le_add (ha.apply hs hh hr hf) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
