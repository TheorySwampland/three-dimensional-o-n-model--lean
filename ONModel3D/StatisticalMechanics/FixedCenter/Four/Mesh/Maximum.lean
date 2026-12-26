module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Stop
import Mathlib.Tactic

/-! Uniform Gaussian tail for the maximum absolute position in one coordinate.
Both signs use the same first crossing, with no loss depending on the grid size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

variable [DecidableEq ι]

private theorem hit_cost {x k : ℝ} (hk : k*Δ ≤ b) (hb : 0 < b) (hr : 0 < r)
    (hx : r ≤ x) :
    r^2/(2*b) ≤ r/b*x - k*(Δ/2*(r/b)^2) := by
  calc
    r^2/(2*b) = r/b*r - b/2*(r/b)^2 := by field_simp; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hx (by positivity)) (by
      linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (r/b))])

theorem markov_event (W : Sample m ι) (i : ι) (hΔ : 0 < Δ) (hb : 0 < b)
    (hm : (m:ℝ)*Δ ≤ b) (hr : 0 < r) (hx : r ≤ maximum W i) :
    Real.exp (r^2/(2*b)) ≤
      Real.exp (total false Δ (stake i r (r/b)) univ W) +
      Real.exp (total false Δ (stake i r (-(r/b))) univ W) := by
  obtain ⟨k,hk,hl⟩ := first_hit hx
  have hk' : (k.val:ℝ)*Δ ≤ b := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) hΔ.le).trans hm
  rw [total_at_hit W i _ hk hl,total_at_hit W i _ hk hl,neg_sq]
  rcases le_total 0 (X W k.val i) with he | he
  · rw [abs_of_nonneg he] at hk
    exact (Real.exp_le_exp.mpr (hit_cost hk' hb hr hk)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [abs_of_nonpos he] at hk
  have hc := hit_cost hk' hb hr hk
  rw [mul_neg, ← neg_mul] at hc
  exact (Real.exp_le_exp.mpr hc).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem maximum_le (m : ℕ) (i : ι) (hΔ : 0 < Δ) (hb : 0 < b)
    (hm : (m:ℝ)*Δ ≤ b) (hr : 0 < r) :
    (law m ι Δ).real {W | r ≤ maximum W i} ≤ 2 * Real.exp (-(r^2/(2*b))) := by
  let f (t : ℝ) (W : Sample m ι) := Real.exp (total false Δ (stake i r t) univ W)
  let z := r/b
  have hu (t) : Integrable (f t) (law m ι Δ) ∧ (∫ W, f t W ∂law m ι Δ) ≤ 1 :=
    exponential hΔ (measurable_stake i r t) false univ
  have hc := mul_meas_ge_le_integral_of_nonneg (f := fun W => f z W + f (-z) W)
    (ae_of_all _ fun W => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    ((hu z).1.add (hu (-z)).1) (Real.exp (r^2/(2*b)))
  rw [integral_add (hu z).1 (hu (-z)).1] at hc
  rw [Real.exp_neg, ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_)
    (Real.exp_pos (r^2/(2*b))).le).trans (hc.trans ?_)
  · exact fun W hW => markov_event W i hΔ hb hm hr hW
  linarith only [(hu z).2,(hu (-z)).2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
