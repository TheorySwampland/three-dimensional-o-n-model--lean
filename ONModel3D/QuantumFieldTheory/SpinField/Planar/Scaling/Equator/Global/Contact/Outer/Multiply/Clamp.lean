module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Norm
import Mathlib.Tactic.Ring

/-! The regularized insertion sandwiches any complex test as a finite
sum of reference matrices with diagonal label masks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Matrix
open scoped Matrix.Norms.L2Operator

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

def mask (a : X → I) (i : I) : Matrix X X ℂ :=
  diagonal fun x => if a x = i then 1 else 0

theorem norm_complex_clamp_le_one {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) {r : ℝ} (hr : 0 < r)
    (a : X → I) : ‖(clamp m a r).map Complex.ofReal‖ ≤ 1 :=
  (Loop.Time.Light.Wave.norm_complex_le _).trans (norm_clamp_le_one hm hr a)

omit [DecidableEq X] in
private theorem cast_clamp (m : X → ℝ) (a : X → I) (r : ℝ) :
    let W := (wave m a).map Complex.ofReal
    (clamp m a r).map Complex.ofReal = W * diagonal (fun i => ((mass m a i + r : ℝ) : ℂ)⁻¹) * Wᵀ := by
  change (clamp m a r).map Complex.ofRealHom = _
  rw [clamp,Matrix.map_mul (f := Complex.ofRealHom),Matrix.map_mul (f := Complex.ofRealHom),
    diagonal_map (map_zero Complex.ofRealHom)]
  simp only [Complex.ofRealHom_eq_coe,Complex.ofReal_inv]
  rfl

theorem sandwich (m : X → ℝ) (a : X → I) (r : ℝ) (T : Matrix X X ℂ) :
    let W := (wave m a).map Complex.ofReal
    let P := (clamp m a r).map Complex.ofReal
    let g := Wᵀ * T * W
    P * T * P = ∑ i, ∑ j,
      (g i j / ((mass m a i + r : ℝ) : ℂ) / ((mass m a j + r : ℝ) : ℂ)) •
        (mask a i * (reference m).map Complex.ofReal * mask a j) := by
  let W := (wave m a).map Complex.ofReal
  let P := (clamp m a r).map Complex.ofReal
  let g := Wᵀ * T * W
  let D := diagonal fun i => ((mass m a i + r : ℝ) : ℂ)⁻¹
  let C := D * g * D
  have hP : P = W * D * Wᵀ := cast_clamp m a r
  have he : P * T * P = W * C * Wᵀ := by
    rw [hP]
    simp only [C,g,Matrix.mul_assoc]
  have hc (i j : I) : C i j = g i j / ((mass m a i + r : ℝ) : ℂ) / ((mass m a j + r : ℝ) : ℂ) := by
    simp only [C,D,mul_diagonal,diagonal_mul,div_eq_mul_inv]
    ring
  have hk (i j : I) (x y : X) :
      (mask a i * (reference m).map Complex.ofReal * mask a j) x y = W x i * W y j := by
    simp only [mask,mul_diagonal,diagonal_mul,reference,Matrix.map_apply,of_apply,
      Complex.ofReal_mul,W,wave_apply]
    split_ifs <;> simp
  have hp (x y : X) : (W * C * Wᵀ) x y = ∑ i, ∑ j, W x i * C i j * W y j := by
    simp only [Matrix.mul_apply,Finset.sum_mul,transpose_apply]
    exact Finset.sum_comm
  change P * T * P = ∑ i, ∑ j,
    (g i j / ((mass m a i + r : ℝ) : ℂ) / ((mass m a j + r : ℝ) : ℂ)) •
      (mask a i * (reference m).map Complex.ofReal * mask a j)
  rw [he]
  ext x y
  simp only [hp,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hk,hc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
