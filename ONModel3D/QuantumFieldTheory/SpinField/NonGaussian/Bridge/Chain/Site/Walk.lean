module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Composite

/-! The numbers at one site as explicit weighted sums over independent bare paths. Paths commute and may be reversed, and all sums are linear in each window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology

section
variable {I E K : Type} [Fintype I]

/-- The value of F in the window a. -/
def weigh (a F : I → ℝ) : ℝ := ∑ i, a i * F i

theorem weigh_comb (T : Finset K) (t : K → ℝ) (a : K → I → ℝ) (F : I → ℝ) :
    weigh (∑ p ∈ T, t p • a p) F = ∑ p ∈ T, t p * weigh (a p) F := by
  simp only [weigh,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem weigh_out (T : Finset K) (t : K → ℝ) (a : I → ℝ) (G : K → I → ℝ) :
    weigh a (fun i => ∑ p ∈ T, t p * G p i) = ∑ p ∈ T, t p * weigh a (G p) := by
  simp only [weigh,Finset.mul_sum,mul_left_comm (t _)]
  exact Finset.sum_comm

theorem weigh_nonneg {a F : I → ℝ} (ha : 0 ≤ a) (hF : ∀ i, 0 ≤ F i) : 0 ≤ weigh a F :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hF i)

theorem weigh_swap (a b : I → ℝ) (f : I → I → ℝ) :
    weigh a (fun i => weigh b (f i)) = weigh b fun j => weigh a fun i => f i j := by
  simp only [weigh,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm ..

variable [DecidableEq I] [Fintype E] (g : Graph I E)

/-- Independent bare paths between the listed pairs of sites. -/
def run : List (I × I) → Reading I
  | [] => Z g
  | p :: l => act (bare g p.1 p.2) (run l)

/-- The normalized mass of independent bare paths. -/
def walk (l : List (I × I)) : ℝ := nu g (run g l)

theorem run_measurable (l : List (I × I)) : Measurable (run g l) := by
  cases l with
  | nil => exact measurable_Z g
  | cons p l => exact measurable_act _ (run_measurable l)

theorem run_below (l : List (I × I)) : Below g (run g l) 1 := by
  induction l with
  | nil => intro r _ _; rw [one_mul]; exact le_rfl
  | cons p l ih => simpa [run] using (capped_bare g p.1 p.2).act ih

theorem walk_nonneg (l : List (I × I)) : 0 ≤ walk g l := nu_nonneg

theorem run_perm {l l' : List (I × I)} (h : l.Perm l') : run g l = run g l' := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [run,run,ih]
  | swap p q l => exact act_comm _ _ (run_measurable g l)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem run_flip (x y : I) (l : List (I × I)) : run g ((x,y) :: l) = run g ((y,x) :: l) :=
  bare_flip g x y (run_measurable g l)

variable {g} {F : Reading I} {d : ℝ≥0∞} {a ψ b : I → ℝ}

omit [DecidableEq I] in
/-- A finite nonnegative combination of readings. -/
theorem nu_sum {f : I → Reading I} (ha : 0 ≤ a) (hf : ∀ y, Below g (f y) d) (hd : d ≠ ∞)
    {H : Reading I} (h : H 1 = ∑ y, ENNReal.ofReal (a y) * f y 1) :
    nu g H = weigh a fun y => nu g (f y) := by
  rw [nu,h,ENNReal.sum_div,ENNReal.toReal_sum fun y _ => by
    rw [mul_div_assoc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hf y).top hd)]
  exact Finset.sum_congr rfl fun y _ => by
    rw [mul_div_assoc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ha y)]
    rfl

theorem nu_leg (ha : 0 ≤ a) (hd : d ≠ ∞) (hF : Below g F d) (x : I) :
    nu g (act (mix g (spot x) a) F) = weigh a fun c => nu g (act (bare g x c) F) :=
  nu_sum ha (fun c => by simpa using (capped_bare g x c).act hF) hd (act_spot g x a F 1)

theorem nu_arm (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (hd : d ≠ ∞) (hF : Below g F d) (hm : Measurable F) (x : I) :
    nu g (act (arm g (spot x) ψ b) F) = weigh ψ fun y => weigh b fun c =>
      nu g (act (bare g x y) (act (bare g y c) F)) := by
  have hc (y : I) : Below g (act (mix g (spot y) b) F)
      (d * ENNReal.ofReal ((∑ i, spot y i) * ∑ i, b i)) :=
    (capped_mix (spot_nonneg y) hb).act hF
  have hs (y : I) : Below g (act (mix g (spot y) b) F) (d * ENNReal.ofReal (∑ i, b i)) := by
    have := hc y
    rwa [show ∑ i, spot y i = 1 by simp [spot],one_mul] at this
  rw [nu_sum (f := fun y => act (bare g x y) (act (mix g (spot y) b) F)) hψ
    (fun y => by simpa using (capped_bare g x y).act (hs y))
    (ENNReal.mul_ne_top hd ENNReal.ofReal_ne_top) (by
      rw [act_arm g _ _ _ hm]
      exact Finset.sum_congr rfl fun y _ => by rw [act_both])]
  refine congrArg (weigh ψ) (funext fun y => ?_)
  rw [act_comm _ _ hm,nu_leg hb hd (by simpa using (capped_bare g x y).act hF)]
  exact congrArg (weigh b) (funext fun c => by rw [act_comm _ _ hm])
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
