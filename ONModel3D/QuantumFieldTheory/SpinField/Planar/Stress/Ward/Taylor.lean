module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Traction
public import StressTensor.Ward.Taylor

/-! The constant and linear terms at one magnetic insertion. A uniform second-order
Taylor bound for the velocity controls the remaining flux by the second absolute
moment of the traction on the transition shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT

variable {n k : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {y : Config 2 n}

/-- Response to a constant translation at a single magnetic point. -/
def translation (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (b : Fin 3) (k : ℕ) (y : Config 2 n) : ℝ :=
  mode G l k y i b (fun _ => 1)

/-- Response to the affine velocity `(x - yᵢ)ₐ e_b`. -/
def affine (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (a b : Fin 3) (k : ℕ) (y : Config 2 n) : ℝ :=
  mode G l k y i b (fun x => (x - y i) a)

/-- A nonnegative error budget, without cancellations of signs. -/
def quadratic (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (b : Fin 3) (k : ℕ) (y : Config 2 n) : ℝ :=
  ∫ x, |traction G l k y i b x| * ‖x - y i‖^2

theorem quadratic_nonneg (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (b : Fin 3) (k : ℕ) (y : Config 2 n) : 0 ≤ quadratic G l i b k y :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

private theorem mode_sum (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) (u : Fin 3 → Point 2 → ℝ)
    (hu : ∀ a, Continuous (u a)) :
    mode G l k y i b (fun x => ∑ a, u a x) = ∑ a, mode G l k y i b (u a) := by
  simp only [mode, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [integral_finsetSum _ (fun a _ => traction_integrable hg h l i b (hu a))]

/-- Scalar Taylor remainder at a selected magnetic point. -/
def rest (u : RealTest) (p x : Point 2) : ℝ :=
  u x - (u p + fderiv ℝ u p (x-p))

theorem rest_bound (u : RealTest) (p x : Point 2) :
    |rest u p x| ≤ SchwartzMap.seminorm ℝ 0 2 u * ‖x-p‖^2 := by
  simpa only [add_sub_cancel, rest] using StressTensor.Ward.first_bound u p (x-p)

theorem rest_continuous (u : RealTest) (p : Point 2) : Continuous (rest u p) :=
  u.continuous.sub (continuous_const.add
    ((fderiv ℝ u p).continuous.comp (continuous_id.sub continuous_const)))

theorem mode_taylor (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) (u : RealTest) :
    mode G l k y i b u =
      u (y i) * translation G l i b k y +
        (∑ a : Fin 3, wardPartial ℝ a u (y i) * affine G l i a b k y) +
        mode G l k y i b (rest u (y i)) := by
  let U (a : Fin 3) (x : Point 2) := wardPartial ℝ a u (y i) * (x-y i) a
  have hU (a : Fin 3) : Continuous (U a) :=
    continuous_const.mul ((continuous_apply a).comp (continuous_id.sub continuous_const))
  have he : ⇑u = (fun _ => u (y i) * (1 : ℝ)) + (fun x => ∑ a, U a x) + rest u (y i) := by
    funext x
    have hsum : (∑ a, U a x) = fderiv ℝ u (y i) (x-y i) := by
      simpa only [U, wardPartial_apply, smul_eq_mul, mul_comm] using
        ward_directional (fderiv ℝ u (y i)) (x-y i)
    rw [Pi.add_apply, Pi.add_apply, hsum, mul_one, rest, add_sub_cancel]
  have hsum : Continuous (fun x => ∑ a, U a x) := continuous_finsetSum _ fun a _ => hU a
  conv_lhs => rw [he]
  rw [mode_add hg h l i b (continuous_const.add hsum) (rest_continuous u (y i)),
    mode_add hg h l i b continuous_const hsum, mode_sum hg h l i b U hU]
  simp only [translation, affine, U, mode_const_mul]

theorem quadratic_integrable (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) :
    Integrable (fun x => |traction G l k y i b x| * ‖x-y i‖^2) := by
  refine ((traction_continuous hg h l i b).abs.mul
    ((continuous_id.sub continuous_const).norm.pow 2)).integrable_of_hasCompactSupport ?_
  exact ((traction_compact G l k y i b).comp_left (g := abs) abs_zero).mul_right

theorem mode_rest_bound (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) (u : RealTest) :
    |mode G l k y i b (rest u (y i))| ≤
      SchwartzMap.seminorm ℝ 0 2 u * quadratic G l i b k y := by
  rw [mode, abs_neg, quadratic, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (traction_integrable hg h l i b (rest_continuous _ _)).abs
      ((quadratic_integrable hg h l i b).const_mul _) ?_)
  intro x
  dsimp only
  rw [abs_mul, mul_left_comm (SchwartzMap.seminorm ℝ 0 2 u)]
  exact mul_le_mul_of_nonneg_left (rest_bound u (y i) x) (abs_nonneg _)

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
