module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Geometry

/-! Application of the time-window estimate to the weak-field band. Both
the squared magnetization and the mean number of field legs gain four
powers of the ratio of the interpolation width to the octave radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open PhaseDiagram.Threshold (Side Cube)
open Annulus (width)
open Parameter (v ε)
open Response (Good volume form near far)

variable {N : ℕ+} {β s A B : ℝ} {n a : ℕ} {L : Side} {P : Trial N β s n a L}

theorem field_leg (hA : 0 < A) (hs : Small P A) {x : Cube L} (hx : x ∈ P.inner) :
    P.f x * P.graph.m P.f x ≤ (A+2) * (v s)^2 * s * (width s / (a:ℝ))^4 := by
  have hf : P.f x = v s * ε s := by
    rw [Trial.f, Pi.smul_apply, smul_eq_mul, P.weight_inner hx]
  have he := P.scale.weak a P.lower P.upper
  have hp := zero_le_one.trans P.scale.one_le
  have hv := P.scale.v_pos
  have hm := m_bound hs (P.inner_subset hx)
  rw [hf]
  refine (mul_le_mul_of_nonneg_left hm (mul_nonneg hv.le P.scale.ε_pos.le)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hv.le)
    (show 0 ≤ (A+2) * v s * s * (width s / (a:ℝ))^2 by positivity)).trans_eq ?_
  ring

theorem upper (hA : 0 < A) (hs : Small P A) (hg : Good N β B) :
    (v s)^2 * form P.b P.φ P.T ≤ B * ((n:ℝ)^2 * volume L *
      ((A+2) * (v s)^2 * s * (width s / (a:ℝ))^4) +
      ((A+2) * v s * s * (width s / (a:ℝ))^2)^2 * near n P.T +
      far n P.T) := by
  have hp := zero_le_one.trans P.scale.one_le
  rw [← Response.form_smul]
  exact hg P.data L (H := P.inner) (H' := P.outer) (φ := P.φ)
    (M := (A+2) * v s * s * (width s / (a:ℝ))^2)
    (U := (A+2) * (v s)^2 * s * (width s / (a:ℝ))^4)
    P.field_range P.hn P.size P.slope P.active P.neighbor
    (fun _ hx => m_bound hs hx) (fun _ hx => field_leg hA hs hx) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end
