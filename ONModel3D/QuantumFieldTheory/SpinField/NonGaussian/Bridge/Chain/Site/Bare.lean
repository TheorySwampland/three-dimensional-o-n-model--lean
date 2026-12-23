module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Order

/-! The centred square on one bare path. Read in real numbers, the six orders of the site and two marks dominate the mixed term for every nonnegative centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal

section
variable {I : Type} [Fintype I]

theorem weigh_add (a f h : I → ℝ) : weigh a (fun i => f i + h i) = weigh a f + weigh a h := by
  simp only [weigh,mul_add,Finset.sum_add_distrib]

theorem weigh_mul (a f : I → ℝ) (c : ℝ) : weigh a (fun i => c * f i) = c * weigh a f := by
  simp only [weigh,Finset.mul_sum,mul_left_comm c]

theorem weigh_mono {a f h : I → ℝ} (ha : 0 ≤ a) (hf : ∀ i, f i ≤ h i) : weigh a f ≤ weigh a h :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (ha i)
end

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {F : Reading I} {q : I → ℝ}

/-- All paths may be reversed at once. -/
theorem run_mirror (l : List (I × I)) : run g (l.map Prod.swap) = run g l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.map_cons,run,run,ih]; exact bare_flip g p.2 p.1 (run_measurable g l)

/-- The real reading of the three orders. -/
def aroundWalk (x c e y z : I) : ℝ :=
  walk g (line c [x,y,z] e) + (walk g (line c [y,x,z] e) + walk g (line c [y,z,x] e))

omit [DecidableEq I] in
theorem nu_plus {F H : Reading I} {c d : ℝ≥0∞} (hF : Below g F c) (hH : Below g H d) (hc : c ≠ ∞)
    (hd : d ≠ ∞) : nu g (fun r => F r + H r) = nu g F + nu g H :=
  nu_add (hF.top hc) (hH.top hd) rfl

omit [DecidableEq I] in
theorem below_plus {F H : Reading I} {c d : ℝ≥0∞} (hF : Below g F c) (hH : Below g H d) :
    Below g (fun r => F r + H r) (c+d) := fun r hr hu => by
  rw [add_mul]
  exact add_le_add (hF r hr hu) (hH r hr hu)

/-- The second positivity on one bare path from c to e. -/
theorem order_bare {ψ : I → ℝ} (hψ : 0 ≤ ψ) (x c e : I) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * weigh ψ (fun y => walk g (line c [x,y] e) + walk g (line c [y,x] e)) ≤
      t^2 * walk g (line c [x] e) +
        weigh ψ fun y => weigh ψ fun z => aroundWalk g x c e z y + aroundWalk g x c e y z := by
  have hr (L : List I) := run_below g (line c L e)
  have h₁ : (1:ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
  have hA (y z : I) : Below g (around g x c e y z) (1+(1+1)) :=
    below_plus g (hr _) (below_plus g (hr _) (hr _))
  have hAw (y z : I) : nu g (around g x c e y z) = aroundWalk g x c e y z := by
    refine (nu_plus g (hr _) (below_plus g (hr _) (hr _)) h₁ (by finiteness)).trans ?_
    exact congrArg (_ + ·) (nu_plus g (hr _) (hr _) h₁ h₁)
  have e₂ : nu g (act (bare g c e) (fun s => spent ψ 1 s * (spent (spot x) 1 s * Z g s))) =
      weigh ψ (fun y => walk g (line c [x,y] e) + walk g (line c [y,x] e)) := by
    rw [nu_sum hψ (f := fun y r => run g (line c [x,y] e) r + run g (line c [y,x] e) r)
      (fun y => below_plus g (hr _) (hr _)) (by finiteness) (order_two g x c e ψ)]
    exact congrArg (weigh ψ) (funext fun y => nu_plus g (hr _) (hr _) h₁ h₁)
  let G (y : I) : Reading I := fun r => ∑ z, ENNReal.ofReal (ψ z) *
    (around g x c e z y r + around g x c e y z r)
  have hG (y : I) : Below g (G y) (∑ z, ENNReal.ofReal (ψ z) * ((1+(1+1))+(1+(1+1)))) :=
    fun r hr hu => by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_right (below_plus g (hA z y) (hA y z) r hr hu) _
  have htop : (∑ z, ENNReal.ofReal (ψ z) * ((1+(1+1))+(1+(1+1)))) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun z _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)
  have e₃ : nu g (act (bare g c e)
      (fun s => spent ψ 1 s * (spent ψ 1 s * (spent (spot x) 1 s * Z g s)))) =
        weigh ψ fun y => weigh ψ fun z => aroundWalk g x c e z y + aroundWalk g x c e y z := by
    rw [nu_sum hψ hG htop (order_three g x c e ψ)]
    refine congrArg (weigh ψ) (funext fun y => ?_)
    rw [nu_sum hψ (f := fun z r => around g x c e z y r + around g x c e y z r)
      (fun z => below_plus g (hA z y) (hA y z)) (by finiteness) rfl]
    exact congrArg (weigh ψ) (funext fun z =>
      (nu_plus g (hA z y) (hA y z) (by finiteness) (by finiteness)).trans (by rw [hAw,hAw]))
  have h := centred (q := 1) (bare g c e) (spot x) ψ (measurable_Z g) zero_le_one
    (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
  have f₁ : act (bare g c e) (fun s => spent (spot x) 1 s * Z g s) 1 / Z g 1 ≠ ∞ := by
    rw [order_one]; exact (hr [x]).top h₁
  have f₃ : act (bare g c e) (fun s => spent ψ 1 s * (spent ψ 1 s * (spent (spot x) 1 s * Z g s))) 1 /
      Z g 1 ≠ ∞ := by
    rw [order_three,ENNReal.sum_div]
    exact ENNReal.sum_ne_top.mpr fun y _ => by
      rw [mul_div_assoc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hG y).top htop)
  have hh := ENNReal.toReal_mono (by
    rw [ENNReal.add_div,mul_div_assoc]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by finiteness) f₁,f₃⟩)
    (ENNReal.div_le_div_right h (Z g 1))
  rw [ENNReal.add_div,mul_div_assoc,mul_div_assoc,ENNReal.toReal_add
    (ENNReal.mul_ne_top (by finiteness) f₁) f₃,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofNat] at hh
  have e₁ : (act (bare g c e) (fun s => spent (spot x) 1 s * Z g s) 1 / Z g 1).toReal =
      walk g (line c [x] e) := by rw [order_one]; rfl
  rw [e₁] at hh
  rw [← e₂,← e₃]
  exact hh
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
