module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A symmetric contraction interpolates between the norm of a vector and its norm after two steps. Geometric growth and sufficiently fast two-step convergence give summable one-step differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Filter Set Real
open scoped Topology InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {u v x : H} {a b C d : ℝ} {N : ℕ}

theorem middle (hA : ∀ y z, ⟪y,A z⟫_ℂ = ⟪A y,z⟫_ℂ) (x : H) :
    ‖A x‖^2 ≤ ‖x‖ * ‖A (A x)‖ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← hA x]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm ..)

omit [InnerProductSpace ℂ H] in
theorem subtract (hC : 0 ≤ C) (hb : 0 ≤ b) (hab : b ≤ a)
    {f : ℕ → H} (hf : ∀ n, ‖f n - v‖ ≤ C * b^n) (n : ℕ) :
    ‖f n - f (n+1)‖ ≤ C*(1+a)*b^n := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_
  rw [norm_sub_rev v]
  refine (add_le_add (hf n) (hf (n+1))).trans ?_
  rw [pow_succ,← mul_assoc]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity))).trans_eq (by ring)

theorem step (hA : ∀ y z, ⟪y,A z⟫_ℂ = ⟪A y,z⟫_ℂ)
    (hC : 0 ≤ C) (ha : 1 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ (1/2:ℝ)^2)
    {f : ℕ → H} (hf : ∀ n, ‖f n‖ ≤ C*a^n)
    (he : ∀ n, ‖A (A (f n)) - v‖ ≤ C*b^n) (n : ℕ) :
    dist (A (f n)) (A (f (n+1))) ≤ C*(1+a)*(1/2:ℝ)^n := by
  have ha' := zero_le_one.trans ha
  have hb' : b ≤ a :=
    (le_mul_of_one_le_left hb ha).trans (hab.trans (by linarith only [ha]))
  have hu := subtract hC ha' le_rfl (v := (0:H)) (f := f)
    (fun k => by rw [sub_zero]; exact hf k) n
  have hv := subtract hC hb hb' (v := v) (f := fun k => A (A (f k))) he n
  rw [dist_eq_norm,← map_sub]
  apply le_of_sq_le_sq _ (by positivity)
  refine (middle hA _).trans ?_
  rw [map_sub,map_sub (A : H →L[ℂ] H) (A (f n))]
  refine (mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← mul_pow,mul_pow (C*(1+a)),← pow_mul,mul_comm n 2,pow_mul,
    ← sq (C*(1+a))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha' hb) hab n) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
