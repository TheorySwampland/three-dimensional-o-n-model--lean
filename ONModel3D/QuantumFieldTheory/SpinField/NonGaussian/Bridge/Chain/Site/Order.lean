module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Line

/-! Expand the square of a centred time against the time at the site on one path between two windows. The six orders of the two marks and the site give the second positivity on every finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {F : Reading I} {q : I → ℝ}

theorem spent_spot (x : I) (q r : I → ℝ) : spent (spot x) q r = ENNReal.ofReal (q x - r x) := by
  rw [spent,Marks.lag,Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun i _ hi => by
    rw [spot,Pi.single_eq_of_ne hi,ENNReal.ofReal_zero,zero_mul],spot,Pi.single_eq_same,
    ENNReal.ofReal_one,one_mul]

theorem spot_sum (x : I) (f : I → ℝ≥0∞) : ∑ z, ENNReal.ofReal (spot x z) * f z = f x := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun i _ hi => by
    rw [spot,Pi.single_eq_of_ne hi,ENNReal.ofReal_zero,zero_mul],spot,Pi.single_eq_same,
    ENNReal.ofReal_one,one_mul]

/-- The square inequality for a nonnegative time and a nonnegative constant. -/
theorem square_le (c t : ℝ≥0∞) (hc : c ≠ ∞) : 2 * c * t ≤ c^2 + t^2 := by
  by_cases ht : t = ∞
  · subst ht
    simp
  lift c to NNReal using hc
  lift t to NNReal using ht
  exact_mod_cast two_mul_le_add_sq c t

/-- The square of the centred time is nonnegative against the time at x. -/
theorem centred (k : Kernel I) (φ ψ : I → ℝ) (hF : Measurable F) (hq : 0 ≤ q) {c : ℝ≥0∞}
    (hc : c ≠ ∞) :
    2 * c * act k (fun s => spent ψ q s * (spent φ q s * F s)) q ≤
      c^2 * act k (fun s => spent φ q s * F s) q +
        act k (fun s => spent ψ q s * (spent ψ q s * (spent φ q s * F s))) q := by
  have h₀ : Measurable fun s => spent φ q s * F s := (measurable_spent φ q).mul hF
  have h₁ : Measurable fun s => spent ψ q s * (spent φ q s * F s) := (measurable_spent ψ q).mul h₀
  rw [← act_scale _ h₀,← act_scale _ h₁,← act_add _ (h₀.const_mul _)]
  refine Marks.below k hq fun s _ _ => ?_
  have h := mul_le_mul_left (square_le c (spent ψ q s) hc) (spent φ q s * F s)
  refine (Eq.le ?_).trans (h.trans_eq ?_) <;> ring

/-- One mark at x. -/
theorem order_one (x c e : I) : act (bare g c e) (fun s => spent (spot x) 1 s * Z g s) 1 =
    run g (line c [x] e) 1 := by
  rw [bare_lag g c e _ (measurable_Z g),spot_sum]
  rfl

theorem line_spot (x c e : I) (L : List I) :
    act (lineKernel g c L e) (fun s => spent (spot x) 1 s * Z g s) 1 =
      ((List.permutations'Aux x L).map fun L' => run g (line c L' e) 1).sum := by
  rw [line_lag g c L e _ (measurable_Z g) zero_le_one,spot_sum]
  simp only [line_run]

/-- The two orders of the site and one mark. -/
theorem order_two (x c e : I) (ψ : I → ℝ) :
    act (bare g c e) (fun s => spent ψ 1 s * (spent (spot x) 1 s * Z g s)) 1 =
      ∑ y, ENNReal.ofReal (ψ y) * (run g (line c [x,y] e) 1 + run g (line c [y,x] e) 1) := by
  have h₀ : Measurable fun s => spent (spot x) 1 s * Z g s :=
    (measurable_spent _ 1).mul (measurable_Z g)
  rw [bare_lag g c e ψ h₀]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← act_cat _ _ h₀]
  have := line_spot g x c e [y]
  simp only [List.permutations'Aux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero] at this
  exact congrArg _ this

/-- The three orders of the site around two marks in a fixed order. -/
def around (x c e y z : I) : Reading I := fun r =>
  run g (line c [x,y,z] e) r + (run g (line c [y,x,z] e) r + run g (line c [y,z,x] e) r)

/-- The six orders of the site and two marks. -/
theorem order_three (x c e : I) (ψ : I → ℝ) :
    act (bare g c e) (fun s => spent ψ 1 s * (spent ψ 1 s * (spent (spot x) 1 s * Z g s))) 1 =
      ∑ y, ENNReal.ofReal (ψ y) * ∑ z, ENNReal.ofReal (ψ z) *
        (around g x c e z y 1 + around g x c e y z 1) := by
  have h₀ : Measurable fun s => spent (spot x) 1 s * Z g s :=
    (measurable_spent _ 1).mul (measurable_Z g)
  have h₁ : Measurable fun s => spent ψ 1 s * (spent (spot x) 1 s * Z g s) :=
    (measurable_spent _ 1).mul h₀
  rw [bare_lag g c e ψ h₁]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← act_cat _ _ h₁]
  have := line_lag g c [y] e ψ h₀ (q := 1) zero_le_one
  simp only [line_spot,List.permutations'Aux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero] at this
  exact congrArg _ this

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
