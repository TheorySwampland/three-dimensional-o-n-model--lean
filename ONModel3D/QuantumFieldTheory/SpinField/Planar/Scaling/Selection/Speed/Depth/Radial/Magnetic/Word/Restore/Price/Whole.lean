module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convert conditional Jensen into the whole-word bound. No factor is charged for a nonexistent leg. -/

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

private theorem fee {n : ℕ} {v : ℝ} (hB : 1 ≤ B) (hE : 1 ≤ E)
    (hv : n*v ≤ 1) : E^2 + n*v ≤ ((2*B)^n*E)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  have h₂ : 2 ≤ (2*B)^n :=
    (by linarith : (2:ℝ) ≤ 2*B).trans (le_self_pow₀ (by linarith) hn)
  have he : 1 ≤ E^2 := one_le_pow₀ hE
  have h₃ := pow_le_pow_left₀ zero_le_two h₂ 2
  rw [mul_pow]
  linarith only [hv,he,mul_le_mul_of_nonneg_right h₃ (sq_nonneg E)]

variable [IsFiniteMeasure μ] {t : Table} {o : Ω → t.Ω}
    {Y O : t.I → MeasurableSpace Ω} {V : t.I → Ω → ℝ}

theorem whole [DecidableEq t.I] (h : Record μ t o) (hr : Reads μ t o (predict μ Y V))
    (hg : Meet.Marker.Ring μ Y O V K δ) (hB : 1 ≤ B) (hE : 1 ≤ E)
    (hd : t.legs.card * (δ * (K ^ t.legs.card) ^ 2) ≤ 1)
    (hs : Second μ (word t.legs V) E) :
    (∑ x ∈ t.atoms, t.p x * (∏ i ∈ t.legs, (t.leg x i).F)^2) ≤
      ((2*B)^t.legs.card*E)^2 := by
  rw [← h.integral (fun x => (∏ i ∈ t.legs, (t.leg x i).F)^2)]
  have he := integral_congr_ae ((hr.word (Subset.refl t.legs)).mono fun _ hx => congrArg (·^2) hx)
  refine he.trans_le ?_
  exact (hg.second t.legs).trans ((add_le_add hs.2 le_rfl).trans (fee hB hE hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
