module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Reflection
import Mathlib.Tactic

/-! The positive bilinear form on one side of a transverse reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory FixedCenter.Large.Spectrum
open FixedCenter.Large (prismMap)
open QuantumFieldTheory.SpinField.Critical (PreservesBonds integral_torusLaw_affine)
open Periodic (T law)

abbrev Row (N L : ℕ+) (n : ℕ) := ZMod n × ZMod L.val → Spin N

variable {N L : ℕ+} {n q : ℕ} {β : ℝ}

def row (x : ZMod L.val) (σ : T n L → Spin N) : Row N L n :=
  fun p => σ (p.1,x,p.2)

theorem continuous_row (N : ℕ+) (n : ℕ) (x : ZMod L.val) :
    Continuous (row (N := N) (L := L) (n := n) x) :=
  continuous_pi fun p => continuous_apply (p.1,x,p.2)

def reflect {M : ℕ} (q : ℕ) (x : ZMod M) : ZMod M := -(q : ZMod M) - x

def reverse (q : ℕ) (σ : T n L → Spin N) : T n L → Spin N :=
  fun t => σ (t.1,reflect q t.2.1,t.2.2)

theorem reverse_reverse (q : ℕ) (σ : T n L → Spin N) : reverse q (reverse q σ) = σ := by
  funext t
  simp [reverse,reflect]

theorem continuous_reverse (N L : ℕ+) (n q : ℕ) :
    Continuous (reverse (N := N) (L := L) (n := n) q) :=
  continuous_pi fun _ => continuous_apply _

def half (n : ℕ) (L : ℕ+) (q : ℕ) : Set (T n L) := {t | 2*t.2.1.val+q ≤ L.val}

theorem depends_row (F : Row N L n → ℝ) {x : ℕ} (h : 2*x+q ≤ L.val) :
    DependsOn (fun σ => F (row (x : ZMod L.val) σ)) (half n L q) := by
  intro σ τ he
  apply congrArg F
  funext t
  apply he
  change 2 * (x : ZMod L.val).val + q ≤ L.val
  rw [ZMod.val_cast_of_lt (show x < L.val by have := L.pos; omega)]
  exact h

variable [NeZero n]

def pair (β : ℝ) (q : ℕ) (F G : (T n L → Spin N) → ℝ) : ℝ :=
  ∫ σ, F σ * G (reverse q σ) ∂law N L β n

theorem pair_nonneg (hβ : 0 ≤ β) (hL : Even L.val) (hq : q ≤ 1)
    {F : (T n L → Spin N) → ℝ} (hc : Continuous F) (hd : DependsOn F (half n L q)) :
    0 ≤ pair β q F F := by
  obtain ⟨R,he,hs⟩ := reflection n hL L.pos hq
  have hp := R.integral_nonneg hβ hc (by rwa [show R.half = half n L q from Set.ext hs])
  have hr (σ : T n L → Spin N) : σ ∘ R.map = reverse q σ :=
    funext fun t => congrArg σ (he t)
  simp only [hr] at hp
  exact hp

theorem fold_bonds (n M : ℕ) :
    PreservesBonds (prismMap n M) fold (Equiv.refl _) := by
  intro i
  change fold (step (prismMap n M) i) = step (prismMap n M) i ∨
    fold (step (prismMap n M) i) = -step (prismMap n M) i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · left; rw [step_zero]; ext <;> simp [fold]
  · right; rw [step_one]; ext <;> simp [fold]
  · left; rw [step_two]; ext <;> simp [fold]

theorem integral_reverse (β : ℝ) (q : ℕ) (F : (T n L → Spin N) → ℝ) :
    (∫ σ, F (reverse q σ) ∂law N L β n) = ∫ σ, F σ ∂law N L β n := by
  refine Eq.trans ?_ (integral_torusLaw_affine _ _ _ (fold_bonds n L.val)
    (0,-(q : ZMod L.val),0) β F)
  refine integral_congr_ae <| ae_of_all _ fun σ => congrArg F ?_
  funext t
  simp [reverse,reflect,fold,sub_eq_add_neg]

theorem pair_symm (β : ℝ) (q : ℕ) (F G : (T n L → Spin N) → ℝ) :
    pair β q F G = pair β q G F := by
  unfold pair
  rw [← integral_reverse β q (fun σ => F σ * G (reverse q σ))]
  simp only [reverse_reverse,mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
