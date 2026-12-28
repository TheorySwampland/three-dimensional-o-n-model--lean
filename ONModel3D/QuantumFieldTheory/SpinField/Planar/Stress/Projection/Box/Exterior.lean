module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-!
# Contact comparison from two pinned partition bounds

Choose the prediction radius as a fixed fraction of the distance to the
magnetic probes. Resampling and the two cuts cost one prediction norm.
The exterior law is removed using domination of the polynomial square.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (translate)

namespace ContactGrid

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r n : ℕ} {b : Spacing}
    {z : Spacing → Spacing} {D : Calibration} {a : ℕ → Spacing}
    {Δ B : ℝ} {W : Part → Width}

/-- A sup-norm box of physical radius at most one half of the
separating Euclidean radius contains no exterior site. -/
theorem site_outside {j : ℕ} {x y : Site} (hr : 16 * 2^j * (b.val * (r : ℝ)) ≤ 1)
    (h : 1 < ((2 : ℝ)^j)^2 * radius (position b x - position b y)^2) :
    y - x ∉ box (8*r) := by
  intro hy
  let v := position b x - position b y
  have hd : ‖v‖ ≤ b.val * (8 * (r : ℝ)) := by
    unfold v
    rw [← dist_eq_norm]
    refine (dist_position_le b x y).trans (mul_le_mul_of_nonneg_left ?_ b.property.le)
    rw [dist_comm, dist_eq_norm]
    exact_mod_cast mem_box_norm.mp hy
  have hu (i : Fin 3) : ((2 : ℝ)^j)^2 * (v i * v i) ≤ (1/2 : ℝ)^2 := by
    have hi : |v i| ≤ b.val * (8 * (r : ℝ)) := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm v i).trans hd
    rw [← sq, ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)^j)]
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2 : ℝ)^j)).trans ?_
    linarith only [hr]
  change 1 < ((2 : ℝ)^j)^2 * radius v^2 at h
  rw [Geometry.radius_sq, dotProduct, Finset.mul_sum] at h
  have hh := h.trans_le (Finset.sum_le_sum (fun i _ => hu i))
  norm_num [Fin.sum_univ_three] at hh

open WallGate (Cost)

/-- A single signed observable against any exterior polynomial. -/
theorem exterior_polynomial (hν : IsFreeBoundaryState betaChi ν)
    {C A U : ℝ} (hr : 0 < r) (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (ha : ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) A)
    {X : Observable} (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (hu : prediction X r ≤ U) {x : Site} {Y : Finset (Fin n → Site)} {q : (Fin n → Site) → ℝ}
    (hy : ∀ y ∈ Y, q y ≠ 0 → ∀ i, y i - x ∉ box (8*r))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) :
    (∫ σ, X (translate x σ) * polynomial z b l Y q σ ∂ν.toMeasure)^2 ≤
      (C*A*U)^2 * ∫ σ, (polynomial z b (fun _ => 0) Y (fun y => |q y|) σ)^2 ∂ν.toMeasure := by
  obtain ⟨out, hw, φ, hφ, ho⟩ := WallGate.exterior_bound hν hr hC hA hc ha x
  have hf := hw.estimate hν hr hX hs (polynomial_bounded z b l Y q)
    (polynomial_dependsOn z b l hy)
  have hg := hf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (mul_pos hC hA).le) (integral_nonneg fun _ => abs_nonneg _))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hg 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (polynomial_outside_le hν hφ ho hy z b l) (sq_nonneg _)

theorem exteriorComparison_of_cost (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) A)
    (ha : Vanishing a) (ht : TensorPrediction Δ B z D a W) (n : ℕ) :
    ExteriorComparison ν Δ B z D a W n := by
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨A, hA, he⟩ := he
  intro j l t
  let ρ : ℝ := (16 * 2^j)⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  let p (k : ℕ) := ⌊ρ * (a k).val⁻¹⌋₊
  obtain ⟨hp, hb⟩ := floor_radius ha hρ
  obtain ⟨U, hU, hu⟩ := ht (Insertion.pair t) (Insertion.pair_symm t) p ρ hρ hb
  refine ⟨(C*A*U)^2, by positivity, ?_⟩
  filter_upwards [hp.eventually_gt_atTop 0, hp.eventually hc, hp.eventually he, hu]
    with k hk hc' he' htk x Y q hq
  have hs : 16 * 2^j * ((a k).val * (p k : ℝ)) ≤ 1 := by
    have hh := Nat.floor_le (mul_pos hρ (inv_pos.mpr (a k).property)).le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (a k).property.le)
      (by positivity : 0 ≤ (16 : ℝ)*2^j)).trans ?_
    rw [mul_left_comm (a k).val, mul_inv_cancel₀ (a k).property.ne', mul_one]
    exact (mul_inv_cancel₀ (by positivity : (16 : ℝ)*2^j ≠ 0)).le
  exact exterior_polynomial hν hk hC hA hc' he' (readTensor_bounded _ _ _ _ _ _ _ _)
    htk.1 htk.2 (fun y hy hqy i => site_outside hs (hq y hy hqy i)) z (a k) l

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
