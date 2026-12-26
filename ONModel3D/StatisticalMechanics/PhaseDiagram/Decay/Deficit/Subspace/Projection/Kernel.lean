module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Space

/-! Orthogonal projection onto the restricted polynomials. Applying the point
evaluation estimate to the rows of the kernel bounds every entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset

def kernel (k : ℕ) (C : Finset Site) (x y : Site) : ℝ :=
  ∑ i, coord k C i x * coord k C i y

variable {C : Finset Site} {x y o : Site} {k d : ℕ}

theorem kernel_symm (k : ℕ) (C : Finset Site) (x y : Site) : kernel k C x y = kernel k C y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem kernel_zero (k : ℕ) (x : Site) (hy : y ∉ C) : kernel k C x y = 0 :=
  sum_eq_zero fun i _ => by rw [coord_zero hy i, mul_zero]

theorem kernel_value (v : space k C) (x : Site) :
    ∑ y ∈ C, kernel k C x y * value C y v.val = value C x v.val := by
  have h := congrArg ((value C x).comp (space k C).subtype) ((basis k C).sum_repr' v)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  simp only [kernel, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, Submodule.coe_inner, ← value_inner, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [coord, LinearMap.comp_apply, Submodule.subtype_apply]
  ring

theorem kernel_keep (hx : x ∈ C) {e : Triple} (he : ∀ c, e c < k) :
    ∑ y ∈ C, kernel k C x y * ∏ c, (y c:ℝ)^e c = ∏ c, (x c:ℝ)^e c := by
  refine Eq.trans ?_ ((kernel_value ⟨power C e,power_mem C he⟩ x).trans (value_power hx e))
  exact sum_congr rfl fun y hy => congrArg (kernel k C x y * ·) (value_power hy e).symm

theorem kernel_square (k : ℕ) (C : Finset Site) (x y : Site) :
    ∑ z ∈ C, kernel k C x z * kernel k C z y = kernel k C x y := by
  change ∑ z ∈ C, kernel k C x z * (∑ i, coord k C i z * coord k C i y) =
    ∑ i, coord k C i x * coord k C i y
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]
  exact congrArg (· * coord k C i y) (kernel_value (basis k C i) x)

theorem kernel_diag (k : ℕ) (C : Finset Site) (y : Site) :
    ∑ z ∈ C, kernel k C y z ^ 2 = kernel k C y y := by
  refine Eq.trans ?_ (kernel_square k C y y)
  exact sum_congr rfl fun z _ => by rw [sq, kernel_symm k C z y]

theorem kernel_sq_le (o : Site) (hk : 1 ≤ k) (hd : 1 ≤ d) (x y : Site) :
    kernel k (cell o d x) x y ^ 2 ≤ cost k / (d:ℝ)^3 * kernel k (cell o d x) y y := by
  have h : Fits o d k x (kernel k (cell o d x) y) :=
    Fits.sum (v := fun i z => coord k (cell o d x) i y * coord k (cell o d x) i z)
      fun i => (fits_of_mem hd (basis k (cell o d x) i).property).mul _
  rw [kernel_symm]
  exact (h.bound hk hd).trans_eq (congrArg (cost k / (d:ℝ)^3 * ·) (kernel_diag _ _ _))

theorem diagonal_le (o : Site) (hk : 1 ≤ k) (hd : 1 ≤ d) (x : Site) :
    kernel k (cell o d x) x x ≤ cost k / (d:ℝ)^3 := by
  by_cases h : 0 < kernel k (cell o d x) x x
  · refine le_of_mul_le_mul_right ?_ h
    rw [← sq]
    exact kernel_sq_le o hk hd x x
  · exact (not_lt.mp h).trans (by unfold cost; positivity)

theorem kernel_bound (o : Site) (hk : 1 ≤ k) (hd : 1 ≤ d) (x y : Site) :
    |kernel k (cell o d x) x y| ≤ cost k / (d:ℝ)^3 := by
  have hb : 0 ≤ cost k / (d:ℝ)^3 := by unfold cost; positivity
  by_cases hy : y ∈ cell o d x
  · have h := diagonal_le o hk hd y
    rw [cell_eq_of_mem hy] at h
    refine (sq_le_sq₀ (abs_nonneg _) hb).mp ?_
    rw [sq_abs, sq (cost k / _)]
    exact (kernel_sq_le o hk hd x y).trans (mul_le_mul_of_nonneg_left h hb)
  · rwa [kernel_zero k x hy, abs_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
