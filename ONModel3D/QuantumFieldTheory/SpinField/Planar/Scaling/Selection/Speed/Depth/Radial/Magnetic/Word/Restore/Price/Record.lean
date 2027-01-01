module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Whole
import Mathlib.Tactic.Positivity

/-! Keep the geometry factor out of the leg count. It enters the ordinary error once and is absorbed by the depth reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price

open MeasureTheory Filter Finset Real
open Meet.Marker (Second word rest predict Reads Record separate_cost separate_first restoration_cost)
open Meet.Calibration (pairing)
open WordJet (Table)
open scoped Classical

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset I} {f q : I → Ω → ℝ} {E η B K δ : ℝ}

variable [IsFiniteMeasure μ] {t : Table} {o : Ω → t.Ω}
    {Y O : t.I → MeasurableSpace Ω} {V Ψ : t.I → Ω → ℝ} {D c κ θ : ℝ} {J : ℕ}

theorem record [DecidableEq t.I] (h : Record μ t o) (hr : Reads μ t o (predict μ Y V))
    (hg : Meet.Marker.Ring μ Y O V K δ)
    (hB : 1 ≤ B) (hE : 1 ≤ E) (hd : 0 ≤ D) (hc : 0 ≤ c)
    (hl : t.legs.card ≤ J) (hj : 1 ≤ (J:ℝ))
    (hu : K ≤ exp (κ*J)) (hδ : δ ≤ exp (-θ*(J:ℝ)^3))
    (hj' : 2*κ+c+1 ≤ θ*J) (hη : 0 ≤ η) (hη' : η*E ≤ D*exp (-c*J))
    (he : ∀ i ∈ t.legs, Second μ (V i - Ψ i) η)
    (hs : Second μ (word t.legs V) E)
    (hm : ∀ T ⊆ t.legs, ∀ i ∈ t.legs, i ∉ T → Second μ (rest t.legs T i V Ψ) E) :
    (∑ x ∈ t.atoms, t.p x * (∏ i ∈ t.legs, (t.leg x i).F)^2) ≤
      ((2*B)^t.legs.card*E)^2 ∧
    |t.prediction - ∫ x, word t.legs Ψ x ∂μ| ≤
      (2*B*(1+D))^t.legs.card * exp (-c*J) := by
  have h₁ := separate_cost hl hj hc hg.lower hu hg.nonneg hδ hj'
  have h₂ := h₁.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Nat.cast_nonneg _)))
  refine ⟨whole h hr hg hB hE h₂ hs,?_⟩
  have hv (i : t.I) (_ : i ∈ t.legs) : MemLp (V i) 2 μ :=
    .of_bound (hg.measured i).aestronglyMeasurable K (hg.bound i)
  rw [h.prediction hr]
  refine (abs_sub_le _ (∫ x, word t.legs V x ∂μ) _).trans ?_
  refine (add_le_add (hg.first t.legs) (points hη (zero_le_one.trans hE) hv he hm)).trans ?_
  refine le_trans ?_ (restoration_cost hB hd (separate_first hg.lower hg.nonneg h₁) hη')
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (mul_nonneg hη (zero_le_one.trans hE)) (one_le_pow₀ hB)) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
