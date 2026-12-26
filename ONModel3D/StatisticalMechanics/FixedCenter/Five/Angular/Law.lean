module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Bound

/-! The exponential family of conserved directed arrows at fixed radii.
The sufficient statistics are the signed current against the applied
shift and the incoming multiplicities against the logarithms of the radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset PhaseDiagram
open Moderate.Exchange (tableRatio)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

def current (t : E → ℝ) (m : Flow E) : ℝ :=
  ∑ a, (m a : ℝ) * bias t a

def load (u v : E → V) (r : V → ℝ) (m : Flow E) : ℝ :=
  ∑ i, r i * count u v m i

def rescale (w r : V → ℝ) (i : V) : ℝ := w i * Real.exp (r i)

def mass (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (m : Flow E) : ℝ :=
  term u v J t w m / Z u v J t w

omit [Fintype V] [DecidableEq V] in
theorem rescale_nonneg (hw : 0 ≤ w) (r : V → ℝ) : 0 ≤ rescale w r :=
  fun i => mul_nonneg (hw i) (Real.exp_pos _).le

theorem term_rescale (u v : E → V) (J t : E → ℝ) (w r : V → ℝ) (m : Flow E) :
    term u v J t (rescale w r) m = term u v J t w m * Real.exp (load u v r m) := by
  rw [term, term, load, Real.exp_sum, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun i _ => by
    rw [rescale, mul_pow, mul_comm (r i), Real.exp_natCast_mul])

theorem hasSum_load (h : Network u v J D) (t : E → ℝ) (w r : V → ℝ) :
    HasSum (fun m => term u v J t w m * load u v r m)
      ((∑ i, visits u v J t w i * r i) * Z u v J t w) := by
  have hs := hasSum_sum (s := univ)
    (f := fun i m => (term u v J t w m * count u v m i) * r i)
    (a := fun i => visits u v J t w i * Z u v J t w * r i)
    (fun i _ => (hasSum_visits h t w i).mul_right (r i))
  rw [sum_mul]
  simpa only [load, mul_sum, mul_assoc, mul_comm, mul_left_comm] using hs

omit [Fintype V] [DecidableEq V] in
theorem atom_tilt (u v : E → V) (J t : E → ℝ) (m : Flow E) :
    atom u v J t m = atom u v J 0 m * Real.exp (current t m) := by
  classical
  simp only [atom, XY.Current.sector, ite_mul, zero_mul]
  split
  · rw [XY.Current.weight, XY.Current.weight, current, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    have h0 : rate J 0 a = J a.1 / 2 := by simp [rate, bias]
    rw [h0, rate, mul_pow, Real.exp_natCast_mul, div_mul_eq_mul_div]
  · rfl

theorem term_tilt (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (m : Flow E) :
    term u v J t w m = term u v J 0 w m * Real.exp (current t m) := by
  rw [term, term, atom_tilt, mul_right_comm]

theorem term_sq (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (m : Flow E) :
    term u v J t w m ^ 2 =
      term u v J 0 w m * term u v J (fun e => 2 * t e) w m := by
  have he : current (fun e => 2 * t e) m = current t m + current t m := by
    rw [current, current, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold bias
    split <;> ring
  rw [term_tilt _ _ _ t, term_tilt _ _ _ (fun e => 2 * t e), he, Real.exp_add]
  ring

theorem mass_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (m : Flow E) :
    0 ≤ mass u v J t w m := div_nonneg (term_nonneg h t hw m) (Z_pos h t w).le

theorem hasSum_mass (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) :
    HasSum (mass u v J t w) 1 := by
  have he := (hasSum_term u v J t hw).div_const (Z u v J t w)
  rw [div_self (Z_pos h _ _).ne'] at he
  exact he

theorem mass_tilt (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (m : Flow E) :
    mass u v J t w m =
      mass u v J 0 w m * Real.exp (current t m) / tableRatio u v J t w := by
  rw [mass, mass, term_tilt, Z_zero, Z, div_mul_eq_mul_div, div_mul_eq_div_div]

theorem mass_visits (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (i : V) :
    HasSum (fun m => mass u v J t w m * count u v m i) (visits u v J t w i) := by
  have he := (hasSum_visits h t w i).div_const (Z u v J t w)
  rw [mul_div_cancel_right₀ _ (Z_pos h _ _).ne'] at he
  exact he.congr_fun fun _ => div_mul_eq_mul_div _ _ _

theorem mass_tail (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (i : V) (K : ℝ) :
    HasSum (fun m => mass u v J t w m * excess K (count u v m i)) (tail u v J t w i K) := by
  have he := (hasSum_excess h t w i K).div_const (Z u v J t w)
  rw [mul_div_cancel_right₀ _ (Z_pos h _ _).ne'] at he
  exact he.congr_fun fun _ => div_mul_eq_mul_div _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
