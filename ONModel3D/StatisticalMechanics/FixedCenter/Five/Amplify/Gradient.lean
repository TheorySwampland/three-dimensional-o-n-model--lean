module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Raised

/-! Derivatives of the raised price used for the path integral in
centerstep/transfer.md. On every unmodified site the slope is nonnegative,
and the clipped slope is bounded by the mean number of visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b : ℝ} {d w : V → ℝ} {B : Finset V} {i : V}

def grad (u v : E → V) (J t : E → ℝ) (d : V → ℝ) (B : Finset V) (w : V → ℝ) (i : V) : ℝ :=
  (if i ∈ B then 0 else Angular.slope u v J t (raised B d w) i) - Angular.slope u v J 0 w i

theorem continuous_grad (h : Network u v J D) (t : E → ℝ) (d : V → ℝ) (B : Finset V) (i : V) :
    Continuous (fun w => grad u v J t d B w i) := by
  refine Continuous.sub ?_ (Angular.continuous_slope h 0 i)
  by_cases hi : i ∈ B
  · simp only [hi, ↓reduceIte]
    exact continuous_const
  · simp only [hi, ↓reduceIte]
    exact (Angular.continuous_slope h t i).comp (continuous_raised B d)

theorem continuous_G (h : Network u v J D) (t : E → ℝ) (b : ℝ) (d : V → ℝ) (B : Finset V) (i : V) :
    Continuous (fun w => G u v J t b d B w i) := by
  by_cases hi : i ∈ B
  · simp only [G, hi, ↓reduceIte]
    exact continuous_const
  · simp only [G, hi, ↓reduceIte]
    exact ((Coordinate.continuous_phi b (d i)).comp (continuous_apply i)).mul
      (((Angular.continuous_slope h t i).comp (continuous_raised B d)).sub
        (Angular.continuous_slope h 0 i))

theorem grad_nonneg (h : Network u v J D) (t : E → ℝ) (hw : w ∈ Set.Icc 0 d) (hi : i ∉ B) :
    0 ≤ grad u v J t d B w i := by
  rw [grad, ite_eq_right hi, sub_nonneg]
  exact (Angular.slope_mono h hw.1 (le_raised B hw.2) (raised_of_notMem hi).symm).trans
    (Angular.slope_shift h t (raised_mem B hw).1 i)

theorem grad_le (h : Network u v J D) (t : E → ℝ) (B : Finset V) (hw : w ∈ Set.Icc 0 d) (i : V) :
    grad u v J t d B w i ≤ Angular.slope u v J t (raised B d w) i := by
  refine (sub_le_self _ (Angular.slope_nonneg h 0 hw.1 i)).trans ?_
  split
  · exact Angular.slope_nonneg h t (raised_mem B hw).1 i
  · exact le_rfl

theorem grad_on (h : Network u v J D) (hd : Split.Box d) (t : E → ℝ) (hw : w ∈ Set.Icc 0 d)
    (hi : i ∈ B) : grad u v J t d B w i ∈ Set.Icc (-(D^2 / 2)) 0 := by
  rw [grad, ite_eq_left hi, zero_sub]
  exact ⟨neg_le_neg (Angular.slope_le h ⟨hw.1, hw.2.trans hd.small⟩ i),
    neg_nonpos.mpr (Angular.slope_nonneg h 0 hw.1 i)⟩

theorem G_eq (t : E → ℝ) (hi : i ∉ B) :
    G u v J t b d B w i = Coordinate.phi b (d i) (w i) * grad u v J t d B w i := by
  rw [G, grad, ite_eq_right hi, ite_eq_right hi]

theorem G_nonneg (h : Network u v J D) (t : E → ℝ) (hb : 0 < b) (B : Finset V)
    (hw : w ∈ Set.Icc 0 d) (i : V) : 0 ≤ G u v J t b d B w i := by
  by_cases hi : i ∈ B
  · rw [G, ite_eq_left hi]
  rw [G_eq t hi]
  exact mul_nonneg (Coordinate.phi_nonneg hb ⟨hw.1 i, hw.2 i⟩) (grad_nonneg h t hw hi)

theorem G_le (h : Network u v J D) (t : E → ℝ) (hb : 0 < b) (B : Finset V)
    (hw : w ∈ Set.Icc 0 d) (i : V) :
    G u v J t b d B w i ≤ 2 / b * Angular.visits u v J t (raised B d w) i := by
  by_cases hi : i ∈ B
  · rw [G, ite_eq_left hi]
    exact mul_nonneg (by positivity) (Angular.visits_nonneg h t (raised_mem B hw).1 i)
  rw [G_eq t hi, Angular.visits, ← mul_assoc, raised_of_notMem hi]
  exact mul_le_mul (Coordinate.phi_le_left_mul hb ⟨hw.1 i, hw.2 i⟩) (grad_le h t B hw i)
    (grad_nonneg h t hw hi) (mul_nonneg (by positivity) (hw.1 i))

theorem deriv_path (h : Network u v J D) (t : E → ℝ) (B : Finset V)
    {x : ℝ → V → ℝ} {x' : V → ℝ} {s : ℝ} {Q : Set ℝ} (hs : s ∈ Q)
    (hn : ∀ r ∈ Q, x r ∈ Set.Icc 0 d)
    (hx : ∀ i, HasDerivWithinAt (fun r => x r i) (x' i) Q s) :
    HasDerivWithinAt (fun r => A u v J t d B (x r)) (∑ i, grad u v J t d B (x s) i * x' i)
      Q s := by
  let y (r : ℝ) := raised B d (x r)
  let y' (i : V) := if i ∈ B then 0 else x' i
  have hy (i : V) : HasDerivWithinAt (fun r => y r i) (y' i) Q s := by
    by_cases hi : i ∈ B
    · simp only [y, y', raised_of_mem hi, hi, ↓reduceIte]
      exact (hasDerivAt_const s _).hasDerivWithinAt
    · simp only [y, y', raised_of_notMem hi, hi, ↓reduceIte]
      exact hx i
  have h₁ := Angular.deriv_path h t (x := y) hs (fun _ hr => (raised_mem B (hn _ hr)).1) hy
  have h₂ := Angular.deriv_path h 0 (x := x) hs (fun _ hr => (hn _ hr).1) hx
  refine (h₁.fun_sub h₂).congr_deriv ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    simp only [grad, y, y', sub_mul, ite_mul, mul_ite, mul_zero, zero_mul]

theorem deriv_update (h : Network u v J D) (t : E → ℝ) (B : Finset V) (hw : w ∈ Set.Icc 0 d)
    (i : V) {s : ℝ} (hs : s ∈ Set.Icc 0 (d i)) :
    HasDerivWithinAt (fun z => A u v J t d B (Function.update w i z))
      (grad u v J t d B (Function.update w i s) i) (Set.Icc 0 (d i)) s := by
  have hm (r : ℝ) (hr : r ∈ Set.Icc 0 (d i)) : Function.update w i r ∈ Set.Icc 0 d := by
    refine ⟨Angular.update_nonneg hw.1 i hr.1, fun j => ?_⟩
    by_cases hj : j = i
    · subst j; rw [Function.update_self]; exact hr.2
    · rw [Function.update_of_ne hj]; exact hw.2 j
  refine (deriv_path h t B (x := fun r => Function.update w i r)
    (x' := Pi.single i 1) hs hm (fun j => ?_)).congr_deriv ?_
  · by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Pi.single_eq_same]
      exact (hasDerivAt_id' _).hasDerivWithinAt
    · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      exact (hasDerivAt_const _ _).hasDerivWithinAt
  · rw [sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same, mul_one]
    exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
