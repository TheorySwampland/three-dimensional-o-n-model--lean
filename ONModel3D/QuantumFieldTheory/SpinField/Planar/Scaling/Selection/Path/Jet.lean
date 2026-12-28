module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Derivative
import Mathlib.Tactic.Positivity

/-! The bounded coefficient ideal controls the derivative of a moving
Taylor polynomial by its drift. Enlarging the error by the size of the
evaluated drift permits arbitrary relative sizes of the two quantities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Asymptotics Meet
open scoped Topology

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {w : ι → ℝ} {k : ℕ}
    {g : ι → FormalMultilinearSeries ℝ E E} {p : ι → FormalMultilinearSeries ℝ E T}

/-- Quadratic speed errors may be included in any larger nonnegative
allowance without changing the multiplier. -/
theorem multiple_enlarge (h : Multiple l w p g) {u : ι → ℝ}
    (hu : ∀ᶠ i in l, w i ^ 2 ≤ u i) : Multiple l u p g := by
  obtain ⟨A, hA, he⟩ := h
  refine ⟨A, hA, fun j N => ?_⟩
  obtain ⟨C, hC, hb⟩ := he j (2 * N)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hu, hb] with i hi hi' x
  apply (hi' x).trans
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) hi N) hC.le) (by positivity)

/-- The error budget for the derivative of an order-`k` truncation. -/
def expense (g : ι → FormalMultilinearSeries ℝ E E) (k : ℕ)
    (y : ι → E) (w : ι → ℝ) (i : ι) : ℝ :=
  ‖jet g k y i‖ + ‖y i‖ ^ k + w i ^ 2

theorem jet_multiple (h : Multiple l w p g) (hg : BoundedCoeff l g)
    (hy : Tendsto y l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hz : Tendsto (fun i => (g i).partialSum (k+2) 0) l (𝓝 0)) :
    jet p k y =O[l] expense g (k+1) y w := by
  let u (i : ι) := w i ^ 2 + ‖jet g (k+1) y i‖
  have hv : Tendsto (jet g (k+1) y) l (𝓝 0) := by
    have hs := hg.jet_sub (k+1) hy (tendsto_const_nhds (x := (0 : E)))
    simp only [sub_zero] at hs
    have hz' : Tendsto (jet g (k+1) (fun _ => 0)) l (𝓝 0) := hz
    simpa only [sub_add_cancel, zero_add] using (hs.trans_tendsto hy).add hz'
  have hu : Small l y u := by
    refine ⟨hy, ?_, Eventually.of_forall fun i => add_nonneg (sq_nonneg _) (norm_nonneg _)⟩
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using (hw.pow 2).add hv.norm
  have hj : jet g (k+1) y =O[l] error y u k 1 := by
    apply IsBigO.of_norm_le
    intro i
    rw [error, pow_one]
    exact (le_add_of_nonneg_left (sq_nonneg (w i))).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ ‖y i‖ ^ (k+1)))
  have ht := (hg.tail hy (Nat.le_succ k)).trans (hu.power k 1)
  have hm := multiple_enlarge h (u := u)
    (Eventually.of_forall fun i => le_add_of_nonneg_right (norm_nonneg _))
  have he := hm.evaluate hg hu (ht.congr_of_sub.mp hj)
  exact he.congr_right fun i => by simp only [expense, error, u, pow_one]; ac_rfl

theorem derivative_error {q : ι → FormalMultilinearSeries ℝ E (E →L[ℝ] T)}
    {W : ι → E →L[ℝ] T}
    (hm : Multiple l w (fun i => (p i).derivSeries - q i) g) (hg : BoundedCoeff l g)
    (hy : Tendsto y l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hz : Tendsto (fun i => (g i).partialSum (k+2) 0) l (𝓝 0))
    (hq : (fun i => W i - jet q k y i) =O[l] fun i => ‖y i‖ ^ (k+1)) :
    (fun i => fderiv ℝ ((p i).partialSum (k+2)) (y i) - W i) =O[l]
      expense g (k+1) y w := by
  have he : (fun i => ‖y i‖ ^ (k+1)) =O[l] expense g (k+1) y w := by
    apply IsBigO.of_norm_le
    intro i
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y i‖ ^ (k+1)), expense]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  apply ((jet_multiple hm hg hy hw hz).sub (hq.trans he)).congr_left
  intro i
  rw [(derivative_partialSum (p i) (k+1) (y i)).fderiv]
  simp only [jet_eq_sum, term, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
