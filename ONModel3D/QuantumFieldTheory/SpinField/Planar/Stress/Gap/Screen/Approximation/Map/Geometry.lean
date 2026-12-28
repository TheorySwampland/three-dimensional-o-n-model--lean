module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Placement

/-! # Uniform lattice geometry after rounding a placement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Transport

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a L δ ε : ℝ}
    {n : ℕ → ℕ} {A r m : ℕ} {F : Point 2 → Point 2} {φ : Point 2 → ℝ}

variable {B D : ℝ}

theorem placed_injective (hr : 0 < r) (hL : 0 < L) (ha : 2 * L < a)
    (hF : ∀ x ∈ region, ∀ y ∈ region, dist x y ≤ L * dist (F x) (F y)) :
    Set.InjOn (placed F a r) (shell r : Set Site) := by
  intro x hx y hy he
  by_contra hxy
  let X := position (mesh r) x
  let Y := position (mesh r) y
  have hu : 0 < a := (by positivity : 0 < 2 * L).trans ha
  have hb := (mesh r).property
  have hs : (mesh r).val ≤ dist X Y := by
    rw [site_distance]
    exact le_mul_of_one_le_right hb.le (site_apart hxy)
  have hx' := placed_dist F a r x
  rw [he, dist_comm] at hx'
  have ht : dist (a • F X) (a • F Y) ≤ (mesh r).val + (mesh r).val :=
    (dist_triangle _ _ _).trans (add_le_add hx' (placed_dist F a r y))
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hu] at ht
  have hd : dist X Y ≤ L * dist (F X) (F Y) :=
    hF _ (shell_region hr hx) _ (shell_region hr hy)
  linarith only [mul_le_mul_of_nonneg_left (hs.trans hd) hu.le,
    mul_le_mul_of_nonneg_left ht hL.le, mul_lt_mul_of_pos_right ha hb]

theorem placed_lipschitz (hr : 0 < r) (ha : 0 < a)
    (hF : ∀ x ∈ region, ∀ y ∈ region, dist (F x) (F y) ≤ L * dist x y)
    (hA : 2 + a * L ≤ (A:ℝ)) (x : Site) (hx : x ∈ shell r) (y : Site) (hy : y ∈ shell r) :
    dist (placed F a r x) (placed F a r y) ≤ A * dist x y := by
  by_cases he : x = y
  · simp [he]
  let X := position (mesh r) x
  let Y := position (mesh r) y
  have hb := (mesh r).property
  have h₁ := placed_dist F a r x
  have h₂ := placed_dist F a r y
  rw [dist_comm] at h₂
  have h₃ := dist_triangle4 (position (mesh r) (placed F a r x)) (a • F X)
    (a • F Y) (position (mesh r) (placed F a r y))
  have hd : dist (F X) (F Y) ≤ L * dist X Y :=
    hF _ (shell_region hr hx) _ (shell_region hr hy)
  have hu : (mesh r).val ≤ (mesh r).val * dist x y :=
    le_mul_of_one_le_right hb.le (site_apart he)
  rw [site_distance] at hd
  rw [site_distance, dist_smul₀, Real.norm_eq_abs, abs_of_pos ha] at h₃
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA dist_nonneg)
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [h₁,h₂,h₃,hu,mul_le_mul_of_nonneg_left hd ha.le]

theorem placed_inside (hr : 0 < r) (ha : 0 < a)
    (hF : ∀ x ∈ region, ‖F x‖ ≤ B) (hA : 1 + a * B ≤ (A:ℝ))
    (x : Site) (hx : x ∈ shell r) : placed F a r x ∈ box (A*r) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hu : (mesh r).val ≤ 1 := by rw [mesh_val hr]; exact inv_le_one_of_one_le₀ hr'
  have hd := dist_triangle (position (mesh r) (placed F a r x))
    (a • F (position (mesh r) x)) 0
  rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hd
  have hh := hd.trans ((add_le_add ((placed_dist F a r x).trans hu)
    (mul_le_mul_of_nonneg_left (hF _ (shell_region hr hx)) ha.le)).trans hA)
  rw [show ‖position (mesh r) (placed F a r x)‖ = (mesh r).val * ‖placed F a r x‖
    from norm_sample_site _ _, mesh_val hr, ← div_eq_inv_mul,
    div_le_iff₀ (Nat.cast_pos.mpr hr)] at hh
  rw [mem_box_norm, Nat.cast_mul]
  exact hh

theorem multiplier_bound (hr : 0 < r) (ha : 0 < a)
    (hφ : ∀ x ∈ region, ‖φ x‖ ≤ D) (hA : a^Δ * D ≤ (A:ℝ))
    (x : Site) (hx : x ∈ shell r) : |multiplier φ Δ a r x| ≤ A := by
  have hh := hφ _ (shell_region hr hx)
  rw [Real.norm_eq_abs] at hh
  rw [multiplier, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha _)]
  exact (mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos ha _).le).trans hA

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
