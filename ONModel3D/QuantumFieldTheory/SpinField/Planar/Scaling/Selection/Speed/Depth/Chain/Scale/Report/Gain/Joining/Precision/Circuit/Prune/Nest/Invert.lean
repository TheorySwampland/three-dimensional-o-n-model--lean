module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Tame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restricting to a child pays for the change in conformal scale under the next inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Network.Diagram (radius_triangle radius_distance_comm)
open Stress.Geometry (radius_smul radius_pos)
open Critical (Spacing)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {x y z u v : Point 2} {r R t : ℝ} {f : Point 2 → Point 2} {k : Point 2 → ℝ}

private theorem ratio_bound {a b c d w : ℝ}
    (hr : 0 < R) (hr' : 2*R ≤ r) (ha : 0 < a) (hb : 0 < b)
    (hc : 1/4 ≤ c) (hd : 0 < d) (hw : 0 ≤ w)
    (hu : a ≤ b + b * (w/(16*r))) (hv : d ≤ a*b*w + c)
    (hk : 128*a^2*R ≤ 1) :
    a/c ≤ b/d + b/d * (w/(16*R)) := by
  have hc' : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hl : 1/(16*r) ≤ 1/(32*R) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hr'])
  have ht : a^2 ≤ c/(32*R) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hk,hc])
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ b*w by positivity)
  have h₂ : a ≤ b + b*w/(32*R) := by
    rw [← mul_div_assoc] at hu
    simp only [← mul_div_assoc,mul_one] at h₁
    exact hu.trans (add_le_add le_rfl h₁)
  rw [div_mul_eq_mul_div,← add_div,div_le_div_iff₀ hc' hd]
  refine (mul_le_mul_of_nonneg_left hv ha.le).trans ?_
  have hm := mul_le_mul_of_nonneg_right h₂ hc'.le
  have hn := mul_le_mul_of_nonneg_right ht (show 0 ≤ b*w by positivity)
  calc
    a*(a*b*w+c) = a^2*(b*w)+a*c := by ring
    _ ≤ c/(32*R)*(b*w)+(b+b*w/(32*R))*c := add_le_add hn hm
    _ = _ := by ring

theorem Tame.invert (h : Tame x r f k)
    (hsub : patch y R ⊆ patch x r) (hR : 0 < R) (hr : 2*R ≤ r)
    (hoff : ∀ z ∈ patch y R, 1/4 ≤ ρ (f z))
    (hl : ∀ z ∈ patch y R, 128*(k z)^2*R ≤ 1) :
    Tame y R (inversion ∘ f) (fun z => k z / ρ (f z)) := by
  have hp (z) (hz : z ∈ patch y R) := h.positive z (hsub hz)
  have hd (z) (hz : z ∈ patch y R) : 0 < ρ (f z) := lt_of_lt_of_le (by norm_num) (hoff z hz)
  have hn (z) (hz : z ∈ patch y R) : f z ≠ 0 := by
    intro he
    have ht := hd z hz
    rw [he] at ht
    simp [QFTInfra.Foundation.radius] at ht
  refine ⟨hR,fun z hz => div_pos (hp z hz) (hd z hz),?_,?_⟩
  · intro u hu v hv
    rw [Function.comp_apply,Function.comp_apply,
      Current.SpinOne.inversion_radius (hn u hu) (hn v hv),h.metric _ (hsub hu) _ (hsub hv)]
    ring
  intro u hu v hv
  refine ratio_bound hR hr (hp _ hu) (hp _ hv) (hoff _ hu) (hd _ hv)
    (radius_nn _) (h.slope _ (hsub hu) _ (hsub hv)) ?_ (hl _ hu)
  have ht := radius_triangle (f v) (f u) 0
  rw [sub_zero,sub_zero,radius_distance_comm (f v) (f u),
    h.metric _ (hsub hu) _ (hsub hv)] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
