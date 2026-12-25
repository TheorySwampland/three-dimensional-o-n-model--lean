module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Definition

/-! Sum the inverse square root of the distance to a face by parallel layers.
The distance is always positive, including for the outermost sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open NonGaussian Bridge.Prediction
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open StatisticalMechanics.Directional (adjacent mem_adjacent)
open QFTInfra.LatticeMaximalCorrelation (axisReflection coord_le_dist_zero)

variable {R : ℕ} {x y : Site}

/-- Depth numbered from zero at the outermost interior layer. -/
def layer (R : ℕ) (e : Side) (x : Site) : ℕ :=
  (level 0 R e - x e.1).natAbs - 1

theorem layer_distance (e : Side) (hx : x ∈ box R) :
    (layer R e x : ℤ) + 1 = |level 0 R e - x e.1| := by
  have h := (box_mem_iff x R).mp hx e.1
  simp only [layer,level,Pi.zero_apply,zero_add,← Int.natCast_natAbs]
  split <;> omega

theorem mirror_coord (R : ℕ) (e : Side) (x : Site) :
    (mirror R e x - x) e.1 = 2 * (level 0 R e - x e.1) := by
  simp [mirror,axisReflection]
  ring

theorem mirror_norm (e : Side) (hx : x ∈ box R) :
    ‖mirror R e x - x‖ = 2 * ((layer R e x : ℝ) + 1) := by
  have he : mirror R e x - x = Pi.single e.1 (2 * (level 0 R e - x e.1)) := by
    funext i
    by_cases h : i = e.1
    · subst i
      rw [Pi.single_eq_same,mirror_coord]
    · simp [mirror,axisReflection,h]
  rw [he,Pi.norm_single,Int.norm_eq_abs,← Int.cast_abs,abs_mul,← layer_distance e hx]
  norm_num

theorem layer_lower (e : Side) (hx : x ∈ box R) :
    (R : ℝ) ≤ ‖x‖ + ((layer R e x : ℝ) + 1) := by
  have h : (R : ℤ) ≤ |x e.1| + ((layer R e x : ℤ) + 1) := by
    rw [layer_distance e hx]
    simp only [level,Pi.zero_apply,zero_add,← Int.natCast_natAbs]
    split <;> omega
  have h' : (R : ℝ) ≤ |(x e.1 : ℝ)| + ((layer R e x : ℝ) + 1) := by exact_mod_cast h
  exact h'.trans (add_le_add (by simpa using coord_le_dist_zero x e.1) le_rfl)

theorem mirror_adjacent (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    2 * layer R e x ≤ ((mirror R e y - y) e.1).natAbs := by
  have hh : -1 ≤ y e.1 - x e.1 ∧ y e.1 - x e.1 ≤ 1 := by
    obtain ⟨i,rfl|rfl⟩ := mem_adjacent.mp hy <;>
      simp only [Pi.add_apply,Pi.sub_apply,Pi.single_apply] <;>
      split <;> omega
  rw [mirror_coord]
  have h := layer_distance e hx
  rw [← Int.natCast_natAbs] at h
  omega

private theorem layer_card (R : ℕ) (e : Side) (k : ℕ) :
    ((box R).filter fun x => layer R e x = k).card ≤ (2*R+1)^2 := by
  let P := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(R:ℤ)) R)
  have hc : P.card = (2*R+1)^2 := by
    simp only [P,Fintype.card_piFinset,Int.card_Icc,Fin.prod_const]
    congr 1
    omega
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun x : Site => x ∘ e.1.succAbove)
  · intro x hx
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ((box_mem_iff x R).mp (Finset.mem_filter.mp hx).1 _)
  · intro x hx y hy he
    obtain ⟨hx,hkx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hky⟩ := Finset.mem_filter.mp hy
    funext i
    by_cases hi : i = e.1
    · subst i
      have h₁ := layer_distance e hx
      have h₂ := layer_distance e hy
      have h₃ := (box_mem_iff x R).mp hx e.1
      have h₄ := (box_mem_iff y R).mp hy e.1
      simp only [level,Pi.zero_apply,zero_add,← Int.natCast_natAbs] at h₁ h₂
      cases h : e.2 <;> simp only [h,Bool.false_eq_true,↓reduceIte] at h₁ h₂ <;> omega
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    exact congrFun he j

private theorem sqrt_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (√((k:ℝ) + 1))⁻¹ ≤ 2 * √(n:ℝ) := by
  let f := fun k : ℕ => √(k:ℝ)
  calc
    _ ≤ ∑ k ∈ Finset.range n, 2 * (f (k+1) - f k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [f,Nat.cast_add,Nat.cast_one]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),
        Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity),
        sq_nonneg (√((k:ℝ)+1) - √(k:ℝ))]
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_range_sub]; simp [f]

theorem layer_sum (e : Side) (hR : 0 < R) :
    ∑ x ∈ box R, (√((layer R e x : ℝ) + 1))⁻¹ ≤ 36 * (R:ℝ)^2 * √(R:ℝ) := by
  have hm : ∀ x ∈ box R, layer R e x ∈ Finset.range (2*R+1) := by
    intro x hx
    have h := (box_mem_iff x R).mp hx e.1
    simp only [layer,level,Pi.zero_apply,zero_add,Finset.mem_range]
    split <;> omega
  have h₁ : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have h₂ : √((2*R+1:ℕ) : ℝ) ≤ 2 * √(R:ℝ) := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  calc
    _ = ∑ k ∈ Finset.range (2*R+1), ∑ x ∈ box R with layer R e x = k,
        (√((layer R e x : ℝ) + 1))⁻¹ := (Finset.sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ k ∈ Finset.range (2*R+1), (3 * (R : ℝ))^2 * (√((k:ℝ) + 1))⁻¹ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => (√((k:ℝ) + 1))⁻¹)
        (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),Finset.sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (Nat.cast_le.mpr (layer_card R e k)).trans ?_
      push_cast
      gcongr
      linarith
    _ ≤ (3 * (R : ℝ))^2 * (2 * (2 * √(R:ℝ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((sqrt_sum _).trans
        (mul_le_mul_of_nonneg_left h₂ zero_le_two)) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
