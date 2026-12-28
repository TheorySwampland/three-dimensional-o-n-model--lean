module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Coefficient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The conformal vector profile has no divergence

The reflection matrix divided by the fourth power of the distance is
transverse in three dimensions. This holds separately for each
polarization of the second current.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Geometry (radius_pos radius_sq)
open Matrix Filter
open scoped Matrix Topology ContDiff

variable {v w : Point 2} {i : Fin 3}

/-- One component of the reflected polarization with the current power. -/
def profile (v w : Point 2) (i : Fin 3) : ℝ :=
  (v i - 2 * w i * (v ⬝ᵥ w) / (w ⬝ᵥ w)) / (w ⬝ᵥ w) ^ 2

theorem dot_pos (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  rw [← radius_sq]
  exact pow_pos (radius_pos hw) 2

theorem profile_smooth (hw : w ≠ 0) (v : Point 2) (i : Fin 3) {m : ℕ∞} :
    ContDiffAt ℝ m (fun p => profile v p i) w := by
  have hs : ContDiff ℝ m fun p : Point 2 => p ⬝ᵥ p := by unfold dotProduct; fun_prop
  have hv : ContDiff ℝ m fun p : Point 2 => v ⬝ᵥ p := by unfold dotProduct; fun_prop
  have hi : ContDiff ℝ m fun p : Point 2 => p i := by fun_prop
  have hne := (dot_pos hw).ne'
  exact (contDiffAt_const.sub (((contDiffAt_const.mul hi.contDiffAt).mul hv.contDiffAt).div
    hs.contDiffAt hne)).div (hs.contDiffAt.pow 2) (pow_ne_zero 2 hne)

/-- A partial derivative is a derivative along a coordinate line. -/
theorem line_derivative {F : Point 2 → ℝ} (hF : DifferentiableAt ℝ F w) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => F (w + t • axis i)) (fderiv ℝ F w (axis i)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => w + t • (axis i : Point 2)) (axis i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i : Point 2)).const_add w
  have hF' : HasFDerivAt F (fderiv ℝ F w) (w + (0 : ℝ) • (axis i : Point 2)) := by
    rw [zero_smul, add_zero]
    exact hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hl

private theorem dot_line (p v : Point 2) (i : Fin 3) (t : ℝ) :
    v ⬝ᵥ (p + t • axis i) = v ⬝ᵥ p + t * v i := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 2
  simp [axis]

private theorem square_line (p : Point 2) (i : Fin 3) (t : ℝ) :
    (p + t • axis i) ⬝ᵥ (p + t • axis i) = p ⬝ᵥ p + 2 * t * p i + t ^ 2 := by
  rw [dot_line, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have h₁ : (axis i : Point 2) ⬝ᵥ p = p i := by simp [axis]
  have h₂ : (p + t • (axis i : Point 2)) i = p i + t := by simp [axis]
  rw [h₁, h₂]
  ring

private theorem scalar_line (a b c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => (a - 2 * (b + t) * (c + t * a) / (s + 2 * t * b + t ^ 2)) /
      (s + 2 * t * b + t ^ 2) ^ 2)
      (-(4 * a * b + 2 * c + 2 * b * a) / s ^ 3 + 12 * b ^ 2 * c / s ^ 4) 0 := by
  have hq : HasDerivAt (fun t : ℝ => s + 2 * t * b + t ^ 2) (2 * b) 0 := by
    have h := (((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const b).const_add s).fun_add
      ((hasDerivAt_id' (0 : ℝ)).fun_pow 2))
    refine h.congr_deriv ?_
    norm_num
  have hq₀ : s + 2 * 0 * b + (0 : ℝ) ^ 2 ≠ 0 := by
    rwa [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, add_zero]
  have h₁ : HasDerivAt (fun t : ℝ => b + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add b
  have h₂ : HasDerivAt (fun t : ℝ => c + t * a) a 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add c).congr_deriv (one_mul a)
  have h := ((((h₁.const_mul 2).fun_mul h₂).fun_div hq hq₀).const_sub a).fun_div (hq.fun_pow 2)
    (pow_ne_zero 2 hq₀)
  refine h.congr_deriv ?_
  simp only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, mul_one, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  field_simp
  ring

theorem profile_line (hw : w ≠ 0) (v : Point 2) (i : Fin 3) :
    fderiv ℝ (fun p => profile v p i) w (axis i) =
      -(4 * v i * w i + 2 * (v ⬝ᵥ w) + 2 * w i * v i) / (w ⬝ᵥ w) ^ 3 +
        12 * w i ^ 2 * (v ⬝ᵥ w) / (w ⬝ᵥ w) ^ 4 := by
  have hd := line_derivative ((profile_smooth hw v i (m := 1)).differentiableAt (by norm_num)) i
  refine hd.unique ?_
  have he : (fun t : ℝ => profile v (w + t • axis i) i) = fun t : ℝ =>
      (v i - 2 * (w i + t) * (v ⬝ᵥ w + t * v i) / (w ⬝ᵥ w + 2 * t * w i + t ^ 2)) /
        (w ⬝ᵥ w + 2 * t * w i + t ^ 2) ^ 2 := by
    funext t
    have hi : (w + t • (axis i : Point 2)) i = w i + t := by simp [axis]
    rw [profile, square_line, dot_line, hi]
  rw [he]
  exact scalar_line (v i) (w i) (v ⬝ᵥ w) (dot_pos hw).ne'

/-- Transversality of the vector profile in three dimensions. -/
theorem profile_divergence (hw : w ≠ 0) (v : Point 2) :
    ∑ i : Fin 3, fderiv ℝ (fun p => profile v p i) w (axis i) = 0 := by
  have hs := (dot_pos hw).ne'
  have h₁ : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := Fin.sum_univ_three _
  have h₂ : w ⬝ᵥ w = w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := Fin.sum_univ_three _
  simp only [profile_line hw, Fin.sum_univ_three]
  field_simp
  rw [h₁, h₂]
  ring

theorem two_profile {G : Mixed} {Δ : ℝ} {x y : Point 2} (hG : IsVectorKernel G Δ) (h : x ≠ y)
    (i : Fin 3) (v : Point 2) : two G (axis i) v x y = transverse G * profile v (x - y) i := by
  have h₁ (p : Point 2) : (axis i : Point 2) ⬝ᵥ p = p i := by simp [axis]
  have h₂ : radius (x - y) ^ 4 = ((x - y) ⬝ᵥ (x - y)) ^ 2 := by
    rw [← radius_sq, ← pow_mul]
  rw [two_eq hG h, h₁, h₁, h₂, radius_sq, profile]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
