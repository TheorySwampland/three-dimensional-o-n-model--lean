module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Mean
import Mathlib.Algebra.BigOperators.Field

/-! Finite posterior means evaluated on the original records. Only the
value on the observed fibre is needed. All identities hold pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}

/-- The second observation is determined by the first. -/
def Sees (u : X → I) (v : X → J) : Prop := ∀ ⦃x y⦄, u x = u y → v x = v y

def fibre (u : X → I) (x : X) : Finset X := univ.filter fun y => u y = u x

def weight (p : Law X) (u : X → I) (x : X) : ℝ := collect u p.mass (u x)

theorem weight_pos (p : Law X) (u : X → I) (x : X) : 0 < weight p u x :=
  sum_pos (fun y _ => p.positive y) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem sees_weight (p : Law X) (u : X → I) : Sees u (weight p u) :=
  fun _ _ h => congrArg (collect u p.mass) h

/-- Conditional law of the positive records in the observed fibre. -/
def slice (p : Law X) (u : X → I) (x : X) : Law ↥(fibre u x) where
  mass y := p.mass y.val / weight p u x
  positive y := div_pos (p.positive _) (weight_pos _ _ _)
  total := by
    rw [← sum_div,sum_coe_sort (fibre u x) p.mass]
    exact div_self (weight_pos p u x).ne'

def expect (p : Law X) (u : X → I) (f : X → ℝ) (x : X) : ℝ :=
  (slice p u x).mean fun y => f y.val

theorem expect_eq (p : Law X) (u : X → I) (f : X → ℝ) (x : X) :
    expect p u f x = collect u (fun y => p.mass y * f y) (u x) / weight p u x := by
  simp only [expect,Law.mean,slice,div_mul_eq_mul_div,← sum_div]
  exact congrArg (· / weight p u x) (sum_coe_sort (fibre u x) fun y => p.mass y * f y)

theorem sees_expect (p : Law X) (u : X → I) (f : X → ℝ) : Sees u (expect p u f) := by
  intro x y h
  rw [expect_eq,expect_eq,h,sees_weight p u h]

theorem expect_congr (p : Law X) (u : X → I) (x : X)
    (h : ∀ y, u y = u x → f y = g y) : expect p u f x = expect p u g x :=
  congrArg (slice p u x).mean (funext fun y => h y.val (mem_filter.mp y.property).2)

theorem expect_mono (p : Law X) (u : X → I) (h : ∀ y, f y ≤ g y) (x : X) :
    expect p u f x ≤ expect p u g x := (slice p u x).mean_mono fun y => h y.val

theorem expect_bound (p : Law X) (u : X → I) (h : ∀ y, |f y| ≤ M) (x : X) :
    |expect p u f x| ≤ M := (slice p u x).abs_mean_bound fun y => h y.val

theorem expect_const (p : Law X) (u : X → I) (c : ℝ) (x : X) :
    expect p u (fun _ => c) x = c := (slice p u x).mean_const c

theorem expect_add (p : Law X) (u : X → I) (f g : X → ℝ) (x : X) :
    expect p u (fun y => f y + g y) x = expect p u f x + expect p u g x :=
  (slice p u x).mean_add (fun y => f y.val) (fun y => g y.val)

theorem expect_sub (p : Law X) (u : X → I) (f g : X → ℝ) (x : X) :
    expect p u (fun y => f y - g y) x = expect p u f x - expect p u g x :=
  (slice p u x).mean_sub (fun y => f y.val) (fun y => g y.val)

theorem expect_known (p : Law X) (h : Sees u f) (x : X) : expect p u f x = f x :=
  (expect_congr p u x fun _ he => h he).trans (expect_const p u (f x) x)

theorem expect_mul (p : Law X) (h : Sees u g) (f : X → ℝ) (x : X) :
    expect p u (fun y => g y * f y) x = g x * expect p u f x := by
  refine Eq.trans (b := expect p u (fun y => g x * f y) x)
    (expect_congr p u x fun y he => congrArg (· * f y) (h he)) ?_
  exact (slice p u x).mean_const_mul _ (fun y => f y.val)

theorem expect_mean (p : Law X) (u : X → I) (f : X → ℝ) :
    p.mean (expect p u f) = p.mean f := by
  let F := fun i => collect u (fun y => p.mass y * f y) i / collect u p.mass i
  have he : expect p u f = F ∘ u := funext (expect_eq p u f)
  rw [he,Law.mean,Function.comp_def,← Meet.Prefix.collect_sum u p.mass F]
  have h := Meet.Prefix.collect_sum u (fun y => p.mass y * f y) fun _ => 1
  simp only [mul_one] at h
  refine Eq.trans (sum_congr rfl fun i hi => ?_) h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact mul_div_cancel₀ _ (weight_pos p u x).ne'

theorem tower (p : Law X) (h : Sees u v) (f : X → ℝ) :
    expect p v (expect p u f) = expect p v f := by
  funext x
  let g := fun y => if v y = v x then (1:ℝ) else 0
  have hg : Sees u g := by
    intro a b he
    simp only [g,h he]
  have hi := expect_mean p u (fun y => g y * f y)
  rw [funext (expect_mul p hg f)] at hi
  rw [expect_eq,expect_eq]
  refine congrArg (· / weight p v x) ?_
  simpa only [Law.mean,g,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,collect,sum_filter] using hi

theorem expect_power (p : Law X) (u : X → I) (f : X → ℝ) (hk : 0 < k) (x : X) :
    |expect p u f x|^k ≤ expect p u (fun y => |f y|^k) x := by
  have h := mean_rpow (slice p u x) (fun y => f y.val) (Nat.one_le_cast.mpr hk)
  simpa only [expect,Real.rpow_natCast] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
