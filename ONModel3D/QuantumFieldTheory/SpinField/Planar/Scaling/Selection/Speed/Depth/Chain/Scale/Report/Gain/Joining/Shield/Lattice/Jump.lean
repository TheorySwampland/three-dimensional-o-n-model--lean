module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Directory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the least number of generations paying for the inner
path spacing. The overshoot is bounded by one block ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}
open Layer (ScaleMap)
variable {T : Type} {f : T ↪ Issue L n} {mask : Issue L n → Prop}
    {r₀ : ℕ} {t u : T}
variable {m₀ : ℕ} {α δ β : ℝ}

variable {d k : ℕ}

structure Jump (m R k m₀ d : ℕ) : Prop where
  positive : 0 < d
  lower : 150*(R:ℝ)*span R k m₀ ≤ (width m:ℝ)^d
  upper : (width m:ℝ)^d ≤ width m*(150*R*span R k m₀)

theorem Choice.jump (c : Choice R k m₀ α δ β) (hm : 0 < m) :
    ∃ d, Jump m R k m₀ d := by
  have hw : (1:ℝ) < width m := by
    exact_mod_cast (show 1 < width m by unfold width; omega)
  have hR : (1:ℝ) ≤ R := Nat.one_le_cast.mpr c.large
  have h₀ : 1 < 150*(R:ℝ)*span R k m₀ :=
    lt_of_lt_of_le (by linarith only [hR] : 1 < 150*(R:ℝ))
      (le_mul_of_one_le_right (by positivity) c.big)
  have h : ∃ d : ℕ, 150*(R:ℝ)*span R k m₀ ≤ (width m:ℝ)^d :=
    ((tendsto_pow_atTop_atTop_of_one_lt hw).eventually
      (Filter.eventually_ge_atTop _)).exists
  have hp := Nat.find_spec h
  have hn : 0 < Nat.find h := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hp
    exact h₀.not_ge hp
  refine ⟨Nat.find h,hn,hp,?_⟩
  have ht := Nat.find_min h (Nat.sub_lt hn (by decide : 0 < 1))
  rw [← Nat.sub_add_cancel hn,pow_succ']
  exact mul_le_mul_of_nonneg_left (not_le.mp ht).le (Nat.cast_nonneg _)

theorem Jump.small (h : Jump m R k m₀ d) (hm : 0 < m)
    (hR : 0 < R) (ha : b+d ≤ a) :
    span R k m₀*size m ℓ N b ≤ spacing (2*((R:ℝ)*size m ℓ N a)/3) (R^2) := by
  have hs := (size_strict (ℓ := ℓ) (N := N) hm).monotone ha
  rw [size_later] at hs
  have hc := (mul_le_mul_of_nonneg_left h.lower (size_pos m ℓ N b).le).trans hs
  rw [spacing,le_div_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) R)]

def renewal (c : Choice R (ranks n R) m₀ α δ β) (hm : 0 < m)
    (ha : Raised f ℓ N) (mask : Issue L n → Prop)
    (ht : ∀ t, L.level (source (f t)) ≤ N)
    (hd : Jump m R (ranks n R) m₀ d) :
    Renewal (folder c hm ha mask) where
  use i j := L.level (source (f j)) + d ≤ L.level (source (f i))
  height i := (cap_home (R := R) (ℓ := ℓ) (ht i)).le
  later i j he := by
    change epoch N (source (f i)) < epoch N (source (f j))
    unfold epoch
    have := hd.positive
    have := ht i
    omega
  finer i j he := size_ratio hm (show L.level (source (f j)) < L.level (source (f i)) from
    lt_of_lt_of_le (Nat.lt_add_of_pos_right hd.positive) he)
  small _ _ he := hd.small hm c.large he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
