module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Vector

/-!
# The two-point function of a vector of dimension two

Rotations around the separation leave a longitudinal and a transverse
coefficient. Two points at unit distance from the pole are fixed by the
inversion, while their reflections differ. This makes the coefficients
opposite. No conservation law is assumed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open ScalarCurrentKernel (transform dimension)
open Stress.Geometry (radius_pos radius_sq radius_smul reflection_apply reflection_orthogonal)
open Matrix
open scoped Matrix

variable {G : Mixed} {Δ r : ℝ} {Q : Frame 2} {u v x y w : Point 2}

/-- The longitudinal and transverse coefficients at unit separation. -/
def longitudinal (G : Mixed) : ℝ := two G (axis 0) (axis 0) (axis 0) 0

def transverse (G : Mixed) : ℝ := two G (axis 1) (axis 1) (axis 0) 0

theorem two_base (hG : IsVectorKernel G Δ) (u v : Point 2) :
    two G u v (axis 0) 0 =
      longitudinal G * (u 0 * v 0) + transverse G * (u ⬝ᵥ v - u 0 * v 0) := by
  have hne := axis_ne 0
  have hflip (k : Fin 3) (hk : k ≠ 0) (i j : Fin 3) :
      two G (reflection (axis k : Point 2) *ᵥ axis i) (reflection (axis k : Point 2) *ᵥ axis j)
        (axis 0) 0 = two G (axis i) (axis j) (axis 0) 0 := by
    have hs := two_similar hG hne (reflection_unit (axis_ne k)) one_pos 0 (axis i) (axis j)
    have h0 : reflection (axis k : Point 2) *ᵥ axis 0 = axis 0 := by
      rw [flip_axis, ite_eq_right hk.symm]
    simpa only [one_smul, add_zero, one_pow, inv_one, one_mul, mulVec_zero, h0] using! hs
  have hneg (i j : Fin 3) : two G (-axis i) (axis j) (axis 0) 0 =
      -two G (axis i) (axis j) (axis 0) 0 := (two_left hG hne (axis j)).map_neg (axis i)
  have hneg' (i j : Fin 3) : two G (axis i) (-axis j) (axis 0) 0 =
      -two G (axis i) (axis j) (axis 0) 0 := (two_right hG hne (axis i)).map_neg (axis j)
  have hoff (i j : Fin 3) (hij : i ≠ j) : two G (axis i) (axis j) (axis 0) 0 = 0 := by
    by_cases hi : i = 0
    · have hs := hflip j (fun h => hij (hi.trans h.symm)) i j
      rw [flip_axis, flip_axis, ite_eq_right hij, ite_eq_left rfl, hneg'] at hs
      linarith
    · have hs := hflip i hi i j
      rw [flip_axis, flip_axis, ite_eq_left rfl, ite_eq_right hij.symm, hneg] at hs
      linarith
  have hswap : two G (axis 2) (axis 2) (axis 0) 0 = transverse G := by
    let p : Point 2 := axis 1 - axis 2
    have hp : p ≠ 0 := by
      intro h
      have := congrFun h 1
      simp [p, axis] at this
    have hr : radius p ^ 2 = 2 := by
      rw [radius_sq]
      simp [p, axis, dotProduct, Fin.sum_univ_three]
      norm_num
    have h0 : reflection p *ᵥ (axis 0 : Point 2) = axis 0 := by
      refine (reflection_apply p _).trans ?_
      rw [hr]
      funext k
      fin_cases k <;> simp [p, axis]
    have h1 : reflection p *ᵥ (axis 1 : Point 2) = axis 2 := by
      refine (reflection_apply p _).trans ?_
      rw [hr]
      funext k
      fin_cases k <;> simp [p, axis]
    have hs := two_similar hG hne (reflection_unit hp) one_pos 0 (axis 1) (axis 1)
    simpa only [one_smul, add_zero, one_pow, inv_one, one_mul, mulVec_zero, h0, h1] using! hs
  rw [linear_sum (two_left hG hne v) u]
  simp only [linear_sum (two_right hG hne (axis _)) v, Fin.sum_univ_three]
  rw [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide), hoff 1 2 (by decide),
    hoff 2 0 (by decide), hoff 2 1 (by decide), hswap]
  have hd : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := Fin.sum_univ_three _
  rw [hd, longitudinal, transverse]
  ring

theorem dot_turn (hQ : Q.transpose * Q = 1) (u v : Point 2) :
    (Q.transpose *ᵥ u) ⬝ᵥ (Q.transpose *ᵥ v) = u ⬝ᵥ v := by
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hQ', one_mulVec]

/-- The two coefficients at any separation. -/
theorem two_general (hG : IsVectorKernel G Δ) (h : x ≠ y) (u v : Point 2) :
    two G u v x y = (radius (x - y) ^ 4)⁻¹ *
      (longitudinal G * ((u ⬝ᵥ (x - y)) * (v ⬝ᵥ (x - y)) / radius (x - y) ^ 2) +
        transverse G * (u ⬝ᵥ v - (u ⬝ᵥ (x - y)) * (v ⬝ᵥ (x - y)) / radius (x - y) ^ 2)) := by
  have hr := radius_pos (sub_ne_zero.mpr h)
  let r := radius (x - y)
  obtain ⟨Q, hQ, hw⟩ := exists_turn (w := r⁻¹ • (x - y)) (by
    rw [radius_smul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hs := two_similar hG (axis_ne 0) hQ hr y (Q.transpose *ᵥ u) (Q.transpose *ᵥ v)
  have hx : r • Q *ᵥ (axis 0 : Point 2) + y = x := by
    rw [hw, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hy : r • Q *ᵥ (0 : Point 2) + y = y := by rw [mulVec_zero, smul_zero, zero_add]
  have hc (p : Point 2) : (Q.transpose *ᵥ p) 0 = p ⬝ᵥ (x - y) / r := by
    have h₁ : (Q.transpose *ᵥ p) ⬝ᵥ (axis 0 : Point 2) = (Q.transpose *ᵥ p) 0 := by simp [axis]
    rw [← h₁, mulVec_transpose, ← dotProduct_mulVec, hw, dotProduct_smul, smul_eq_mul,
      inv_mul_eq_div]
  rw [mulVec_mulVec, mulVec_mulVec, hQ', one_mulVec, one_mulVec, hx, hy, two_base hG, dot_turn hQ,
    hc, hc] at hs
  rw [hs]
  congr 1
  ring

/-- The inversion makes the two coefficients opposite. -/
theorem coefficients_opposite (hG : IsVectorKernel G Δ) :
    longitudinal G = -transverse G := by
  let a : Point 2 := axis 0
  let b : Point 2 := axis 1
  have hab : a ≠ b := by
    intro h
    have := congrFun h 0
    simp [a, b, axis] at this
  have hs := two_inversion hG hab (radius_axis 0) (radius_axis 1) a a
  have h₁ : reflection a *ᵥ a = -a := by rw [flip_axis, ite_eq_left rfl]
  have h₂ : reflection b *ᵥ a = a := by rw [flip_axis, ite_eq_right (by decide)]
  rw [h₁, h₂, (two_left hG hab a).map_neg a] at hs
  have hz : two G a a a b = 0 := by linarith
  have hd : radius (a - b) ^ 2 = 2 := by
    rw [radius_sq]
    simp [a, b, axis, dotProduct, Fin.sum_univ_three]
    norm_num
  have h₃ : a ⬝ᵥ (a - b) = 1 := by simp [a, b, axis, dotProduct, Fin.sum_univ_three]
  have h₄ : a ⬝ᵥ a = 1 := by simp [a, axis]
  have hr : (radius (a - b) ^ 4)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 4 (radius_pos (sub_ne_zero.mpr hab)).ne')
  rw [two_general hG hab, h₃, h₄, hd] at hz
  have := (mul_eq_zero.mp hz).resolve_left hr
  linarith

/-- The conformal form of the current two-point function. -/
theorem two_eq (hG : IsVectorKernel G Δ) (h : x ≠ y) (u v : Point 2) :
    two G u v x y = transverse G *
      ((u ⬝ᵥ v - 2 * (u ⬝ᵥ (x - y)) * (v ⬝ᵥ (x - y)) / radius (x - y) ^ 2) /
        radius (x - y) ^ 4) := by
  rw [two_general hG h, coefficients_opposite hG]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
