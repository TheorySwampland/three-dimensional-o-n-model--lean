module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Pay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! There is no need to fix the number of alternatives at a support.
Their total local fee may be charged before the output size is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

open Translation.Vacuum

variable {u v : Finset (Object (Cell (n*b)))} {s t : Finset (Cell n)}


variable {J : Type} {hb : 0 < b}


open Real (exp)
variable {k : ℕ} {C D : ℝ}

theorem Price.allocate (h : Price n b ha hb k C D) (q : Labels n b ha hb J)
    {fee : J → ℝ} (hn : ∀ j ∈ q.domain, 0 ≤ fee j)
    (hu : u ∈ source n b A ha)
    (hp : ∑ j ∈ fiber q.domain q.label u, fee j ≤ exp ((C+2)*total u-u.card*D)) :
    ∑ j ∈ fiber q.domain q.label u, fee j * exp ((4*(k:ℝ)+2)*(q.site j).card) ≤
      exp ((∑ i ∈ u, Fusion.degree (rate k) i : ℕ):ℝ) := by
  let W := ((∑ i ∈ u, Fusion.degree (rate k) i : ℕ):ℝ)
  let A₀ := (C+2)*total u-u.card*D
  have he : exp W = exp A₀ * exp (W-A₀) := by
    rw [← Real.exp_add,show A₀+(W-A₀) = W by ring]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj',hj''⟩ := Fusion.fiber_entry hj
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hn j hj')
  have hs := (q.move j hj').inside
  rw [hj''] at hs
  unfold W A₀
  linarith only [h.output hu hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
