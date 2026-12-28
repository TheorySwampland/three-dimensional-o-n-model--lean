module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Erasure with a signed terminal test. The exterior lower envelope
is taken separately on each terminal word. It need not have mass one.
Its square and the square of the error are paid for by the actual
terminal law, with no factor counting the terminal configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open UniqueCFT.Report Finset

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

def size (p : Law Ω) (f : Ω → ℝ) := Real.sqrt (p.mean fun x => f x ^ 2)

theorem size_nonneg (p : Law Ω) (f : Ω → ℝ) : 0 ≤ size p f := Real.sqrt_nonneg _

theorem size_sq (p : Law Ω) (f : Ω → ℝ) : size p f ^ 2 = p.mean fun x => f x ^ 2 :=
  Real.sq_sqrt (p.mean_nonneg fun _ => sq_nonneg _)

theorem size_le (p : Law Ω) (f g : Ω → ℝ) (h : ∀ x, |f x| ≤ g x) :
    size p f ≤ size p g := by
  apply Real.sqrt_le_sqrt
  exact p.mean_mono fun x => (sq_abs (f x)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (h x) _)

theorem paired (p : Law Ω) (f g : Ω → ℝ) :
    |p.mean (fun x => f x * g x)| ≤ size p f * size p g := by
  let P : Pair := ⟨Ω,univ,p.mass,p.mass,fun x _ => (p.positive x).le,fun x _ => (p.positive x).le⟩
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun x _ => ?_)
    (Clipping.weighted P f g))
  change |p.mass x * (f x * g x)| ≤ p.mass x * |f x| * |g x|
  rw [abs_mul,abs_mul,abs_of_pos (p.positive x),mul_assoc]

theorem jensen (p : Law Ω) (f : Ω → ℝ) :
    (p.mean fun x => |f x|)^2 ≤ p.mean (fun x => f x ^ 2) := by
  let a := p.mean fun x => |f x|
  have hh : 0 ≤ p.mean (fun x => f x ^ 2 - (2*a)*|f x| + a^2) := by
    apply p.mean_nonneg
    intro x
    nlinarith only [sq_nonneg (|f x|-a),sq_abs (f x)]
  rw [p.mean_add,p.mean_sub,p.mean_const,p.mean_const_mul] at hh
  change 0 ≤ p.mean (fun x => f x ^ 2) - 2*a*a + a^2 at hh
  change a^2 ≤ _
  linarith only [hh]

def absolute (T : Ω → Law Γ) (g : Γ → ℝ) (x : Ω) := (T x).mean fun y => |g y|

theorem absolute_norm (p : Law Ω) (T : Ω → Law Γ) (g : Γ → ℝ) :
    size p (absolute T g) ≤ size (p.bind T) g := by
  apply Real.sqrt_le_sqrt
  rw [Law.bind_mean]
  exact p.mean_mono fun x => jensen (T x) g

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {J : Finset I} {T : (I → A) → Law Γ} {δ : ℝ}

/-- One simultaneous exterior estimate valid for arbitrary terminal
tests, including tests of large amplitude on rare words. -/
theorem envelope (hδ : 0 ≤ δ)
    (ho : ∀ y, LogOscillation J (fun x => (T x).mass y) δ) (g : Γ → ℝ) :
    ∃ G : (I → A) → ℝ, Reads Jᶜ G ∧
      (∀ x, |G x| ≤ absolute T g x) ∧
      ∀ x, |(T x).mean g - G x| ≤ (Real.exp δ - 1) * absolute T g x := by
  choose u hr hp hl hu using fun y => (ho y).exterior (fun x => (T x).positive y)
  refine ⟨fun x => ∑ y, u y x * g y,?_,?_,?_⟩
  · intro x y h
    exact sum_congr rfl fun z _ => by rw [hr z _ _ h]
  · intro x
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul,abs_of_pos (hp y x)]
    exact mul_le_mul_of_nonneg_right (hl y x) (abs_nonneg _)
  intro x
  rw [Law.mean,← sum_sub_distrib,absolute,Law.mean,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hl y x)),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl y x)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hδ)))
  rw [sub_mul,one_mul]
  exact sub_le_sub (hu y x) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
