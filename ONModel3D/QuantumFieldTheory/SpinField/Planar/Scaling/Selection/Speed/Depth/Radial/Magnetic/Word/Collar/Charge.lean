module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Gap

/-! Quadratic separation absorbs the number of possible positions of an annulus even in an exponentially growing input box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


def charge (C c : ℝ) (p n : ℕ) :=
  4*(2*(C*(1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-p)))))

def base (j : ℕ) := exp (-(j:ℝ))

theorem base_pos (j : ℕ) : 0 < base j := exp_pos _
theorem base_small (j : ℕ) : base j ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
theorem base_pow (j M : ℕ) : base j ^ M = exp (-(M:ℝ)*j) := by
  rw [base,← exp_natCast_mul,mul_neg,neg_mul]

theorem cheap (hC : 0 < C) (hc : 0 < c) (M B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ p n : ℕ, (n:ℝ) ≤ exp (B*(j:ℝ)) → p+j^2 ≤ n →
      charge C c p n ≤ base j ^ M := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).eventually_ge_atTop
      ((32*C+2*B+M)/c)] with j hj hj' p n hn hp
  have hv := one_le_exp_iff.mpr (by positivity : 0 ≤ B*(j:ℝ))
  have h₁ : 1 + (n:ℝ) ≤ 2 * exp (B*(j:ℝ)) := (add_le_add hv hn).trans_eq (two_mul _).symm
  have h₂ : (j:ℝ)^2 ≤ (n:ℝ)-p := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hp
  have h₃ : charge C c p n ≤ 32*C*exp (B*(j:ℝ))^2*exp (-(c*(j:ℝ)^2)) := by
    rw [charge]
    refine le_trans ?_ (show 4*(2*(C*(2*exp (B*(j:ℝ)))^2 * exp (-(c*(j:ℝ)^2)))) = _
      by ring).le
    gcongr
  have he : 32*C ≤ exp (32*C) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine h₃.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (exp_pos _).le).trans ?_)
  rw [base_pow,sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have hi : (1:ℝ) ≤ j := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hj') (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 32*C by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
