module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Adjoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use nested panels larger than every logarithmic length and smaller than every fixed reciprocal power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope

open Filter Asymptotics Finset Real
open Meet (PositiveScale window)
open Meet.Green (Slow rate_pos rate_small)
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Classical Topology

variable {I : Type} {l : Filter I} {y f g : I → ℝ} {r s : I → ℕ}
    {δ C : ℝ} {k a b : ℕ}

open Recovery.Layer.Band.Tree (combine le_combine)

structure Panel (l : Filter I) (y : I → ℝ) (s : I → ℕ) : Prop where
  slow : Slow l y (fun i => (s i:ℝ))
  broad : ∀ C > (0:ℝ), ∀ᶠ i in l, C*window y i ≤ s i

theorem Panel.top (h : Panel l y s) (hy : PositiveScale l y) : Tendsto s l atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [h.broad 1 one_pos,hy.window_top.eventually_ge_atTop (r:ℝ)] with i hi hs
  rw [one_mul] at hi
  exact Nat.cast_le (α := ℝ) |>.mp (hs.trans hi)

theorem Panel.decay (h : Panel l y s) (hy : PositiveScale l y) (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ i in l, exp (-(δ*s i)) ≤ y i^k := by
  filter_upwards [h.broad (((k:ℝ)+1)/δ) (by positivity),hy.pos,hy.large] with i hi hp hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at hi
  rw [← exp_log hp,← exp_natCast_mul,exp_le_exp]
  unfold window at hi hu
  linarith only [hi,hu,Nat.cast_nonneg (α := ℝ) k]

theorem Panel.combined (h : Panel l y s) (hy : PositiveScale l y) (m : ℕ) :
    Panel l y (fun i => combine (s i) m) where
  slow := by
    simp only [combine,Nat.cast_add,Nat.cast_mul]
    exact slow_add (h.slow.mul (slow_const hy _)) (slow_const hy _)
  broad C hC := (h.broad C hC).mono fun i hi => hi.trans (Nat.cast_le.mpr (le_combine (s i) m))

theorem Panel.multiple (h : Panel l y s) (hy : PositiveScale l y) (hk : 1 ≤ k) :
    Panel l y (fun i => k*s i) where
  slow := by
    simp only [Nat.cast_mul]
    exact (slow_const hy _).mul h.slow
  broad C hC := (h.broad C hC).mono fun i hi =>
    hi.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hk))

def size (y : I → ℝ) (r : I → ℕ) (k : ℕ) (i : I) := ⌈window y i ^ 2⌉₊ + k*r i

theorem panel (hy : PositiveScale l y) (hr : Slow l y (fun i => (r i:ℝ))) (k : ℕ) :
    Panel l y (size y r k) := by
  constructor
  · have h₀ : Slow l y (fun i => window y i ^ 2) := slow_of_poly hy (isBigO_refl ..)
    have h₁ := slow_of_le (slow_add h₀ (slow_const hy 1))
      (f := fun i => (⌈window y i ^ 2⌉₊:ℝ)) (.of_forall fun i =>
        ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one (sq_nonneg _)).le⟩)
    simp only [size,Nat.cast_add,Nat.cast_mul]
    exact slow_add h₁ ((slow_const hy _).mul hr)
  intro C hC
  filter_upwards [hy.window_top.eventually_ge_atTop C] with i hi
  refine (mul_le_mul_of_nonneg_right hi (hC.le.trans hi)).trans ?_
  rw [← sq]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope
end
