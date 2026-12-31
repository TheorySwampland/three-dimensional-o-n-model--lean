module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Clip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optimizing the truncation estimate at a common scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {σ L : ℝ} {n : ℕ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}

open Polar

theorem raise {X : Field 2 → ℝ} {a b : ℝ} (h : TraceAction M j a X) (hab : a ≤ b) :
    TraceAction M j b X :=
  ⟨h.measurable,fun w => (h.bound w).trans hab,h.inside,
    h.lower.mono le_rfl hab,h.upper.mono le_rfl hab⟩

theorem gauss {X : Lp ℝ 2 Q.toMeasure} (hσ : 0 < σ)
    (hL : σ^2 / rate ≤ L) (ha : RayAction M j X) (ht : Tame Q.toMeasure rate σ X) :
    ∃ (V : Field 2 → ℝ) (Z : Lp ℝ 2 Q.toMeasure),
      TraceAction M j L V ∧ ⇑Z =ᵐ[Q.toMeasure] V ∧ Tame Q.toMeasure rate σ Z ∧
      ‖Z - X‖ ≤ 4 * exp (-(rate/(2*σ^2))*L^2) := by
  have hr := rate_pos
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  let t := rate * L / σ^2
  have ht₀ : 1 ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ (by positivity : 0 < σ^2),
      one_mul,mul_comm]
    exact (div_le_iff₀ hr).mp hL
  have ht₁ : 0 < t := by positivity
  have hp : 0 ≤ t * L := by positivity
  let W := clipped hp (t • X)
  let Z := t⁻¹ • W
  have hw : Tame Q.toMeasure rate (t*σ) (t • X : Lp ℝ 2 Q.toMeasure) :=
    (ht.const_mul ht₁.ne').congr (Lp.coeFn_smul t X).symm
  refine ⟨clip L ∘ X,Z,ha (clip_lip L).continuous zero_lt_one hl ?_ (clip_bound hl.le),?_,?_,?_⟩
  · intro y x
    simpa only [NNReal.coe_one,Real.norm_eq_abs] using (clip_lip L).norm_sub_le y x
  · filter_upwards [Lp.coeFn_smul t⁻¹ W,clipped_ae hp (t • X),Lp.coeFn_smul t X]
      with w h₁ h₂ h₃
    change Z w = clip L (X w)
    rw [show Z w = t⁻¹ * W w from h₁,show W w = clip (t*L) ((t • X : Lp ℝ 2 Q.toMeasure) w)
      from h₂,h₃,Pi.smul_apply,smul_eq_mul]
    have hh : clip (t*L) (t * X w) = t * clip L (X w) := by
      unfold clip
      rw [mul_neg,mul_min_of_nonneg _ _ ht₁.le,mul_neg,mul_min_of_nonneg _ _ ht₁.le]
    rw [hh,inv_mul_cancel_left₀ ht₁.ne']
  · have hz : Tame Q.toMeasure rate (t⁻¹*(t*σ)) Z :=
      ((clipped_tame hp hw).const_mul (inv_ne_zero ht₁.ne')).congr (Lp.coeFn_smul t⁻¹ W).symm
    rwa [inv_mul_cancel_left₀ ht₁.ne'] at hz
  · have he := clipped_error hp (mul_pos ht₁ hσ) hw
    have ee : (t*σ)^2/(2*rate)-t*L = -(rate/(2*σ^2))*L^2 := by
      dsimp [t]
      field_simp
      ring
    rw [ee] at he
    calc ‖Z - X‖ ≤ t * ‖Z - X‖ := le_mul_of_one_le_left (norm_nonneg _) ht₀
      _ = ‖W - t • X‖ := by
        rw [← show ‖t • (Z-X)‖ = t * ‖Z-X‖ by rw [norm_smul,Real.norm_of_nonneg ht₁.le],
          smul_sub,show t • Z = W from smul_inv_smul₀ ht₁.ne' W]
      _ ≤ _ := he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip
end
