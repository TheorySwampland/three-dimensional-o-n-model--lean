module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Branch

/-! # Comparison at integer translates of a chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Harmonic

variable {C N R : ℝ} {ι : Type} [Fintype ι] {X : ℝ → ι → ℝ} {Y : (ι → ℤ) → ℂ}
  {x y : ℝ} {F G : ℂ → ℂ}

theorem Ready.width_le (h : Ready C N R) : 2 * width N ≤ (N^121)⁻¹ := by
  have hp : 0 < N := by linarith only [h.large]
  rw [width, show 122 = 121+1 from rfl, pow_succ, mul_inv]
  have h₁ : 2*N⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
    linarith only [h.large]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (N^121)⁻¹)]

theorem Ready.price (h : Ready C N R) : Real.exp (-(R^(1/5:ℝ))) ≤ seamCost N := by
  have hp : 1 ≤ N := by linarith only [h.large]
  apply Real.exp_le_exp.mpr
  refine neg_le_neg ?_
  have he : N^21 ≤ N^200*(1/5) := by
    linarith only [decay_order h.large (by decide : 21 < 200),
      show 0 ≤ N^21 from pow_nonneg (zero_le_one.trans hp) _]
  exact (he.trans (by linarith only [Real.add_one_le_exp (N^200*(1/5))])).trans
    (power_lower h.lower (by norm_num : (0:ℝ) ≤ 1/5))

private theorem move_coord (t b c : ℝ) : coord t b + (c:ℂ) = coord (t+c) b := by
  rw [coord, coord, Complex.ofReal_add]
  ring

theorem Branch.close (hF : Branch C N R X Y x F) (hG : Branch C N R X Y y G)
    (h : Ready C N R) (hd : (Fintype.card ι:ℝ) ≤ 6*N)
    (t b : ℝ) (k : ℤ) (ht : |t-x| ≤ 2*width N) (htk : |t+k*period-y| ≤ 2*width N)
    (hb : |b| ≤ 2*N^16) :
    ‖F (coord t b) - G (coord (t+k*period) b)‖ ≤ seamCost N := by
  let g (z : ℂ) := G (z + ((k*period : ℝ):ℂ))
  have hg : Differentiable ℂ g := hG.holo.comp (differentiable_id.add_const _)
  have hx (s : ℝ) (hs : |s-t| ≤ (N^121)⁻¹) : |s-x| ≤ 2*(N^121)⁻¹ :=
    (abs_sub_le s t x).trans (by linarith only [hs,ht,h.width_le])
  have hy (s : ℝ) (hs : |s-t| ≤ (N^121)⁻¹) : |s+k*period-y| ≤ 2*(N^121)⁻¹ := by
    refine (abs_sub_le _ (t+k*period) y).trans ?_
    rw [add_sub_add_right_eq_sub]
    linarith only [hs,htk,h.width_le]

  have hg' (s : ℝ) (hs : |s-t| ≤ (N^121)⁻¹) (u : ℝ) (hu : |u| ≤ 4*N^16) :
      ‖g (coord s u)‖ ≤ Real.exp (C*N^17) := by
    unfold g
    rw [move_coord]
    exact hG.bound _ (hy s hs) u hu
  have he (s : ℝ) (hs : |s-t| ≤ (N^121)⁻¹) :
      ‖F s - g s‖ ≤ Real.exp (-(R^(3/10:ℝ))) := by
    unfold g
    rw [← Complex.ofReal_add]
    exact h.real hd hF hG s k (hx s hs) (hy s hs)
  have hq : ‖F (coord t b) - g (coord t b)‖ ≤ seamCost N :=
    (h.pair t F g hF.holo hg (fun s hs => hF.bound s (hx s hs)) hg' he b hb).trans h.price
  unfold g at hq
  rwa [move_coord] at hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
