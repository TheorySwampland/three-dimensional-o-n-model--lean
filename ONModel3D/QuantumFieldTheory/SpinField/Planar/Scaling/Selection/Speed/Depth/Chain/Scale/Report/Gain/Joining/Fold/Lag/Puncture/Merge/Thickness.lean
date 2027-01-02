module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Placement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a polynomial lower radius with room for the full report thickness at the enlarged physical depth. The ceiling in the displacement costs only one extra power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (domain size Placed)
open Survey (Index shell thickness extentBox)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m N P j c g d l R : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {i : Index p} {z v : Site}
    {δ σ a e C D : ℝ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def small (P j : ℕ) (v : Site) : ℕ := 64 * max ⌈‖v‖⌉₊ (j^P)

def large (C : ℝ) (d : ℕ) : ℕ := ⌊(d:ℝ) / C⌋₊

theorem thick (m : ℕ) (hc : 1 ≤ c) (hp : 4*N+10 ≤ P) :
    ∀ᶠ j : ℕ in atTop, width m * (32*thickness 4 ((c*j)^N)) ≤ j^(P-1) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (width m * 32 * c^(N*4))]
    with j hj hh
  rw [TreeJet.Layout.thickness_eq N (one_le_mul_of_one_le_of_one_le hc hj),mul_pow,
    ← Nat.mul_assoc,← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hj (by omega)

theorem small_lower (P j : ℕ) (v : Site) : j^P ≤ small P j v :=
  (le_max_right ⌈‖v‖⌉₊ (j^P)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem small_upper (hj : 128 ≤ j) (v : Site) (P : ℕ) :
    (small P j v:ℝ) ≤ (j:ℝ)^(P+1)*max ‖v‖ 1 := by
  have h : (1:ℝ) ≤ j := Nat.one_le_cast.mpr (by omega)
  have hi : (128:ℝ) ≤ j := by exact_mod_cast hj
  let a := max ‖v‖ 1
  have hh : 1 ≤ a := le_max_right ..
  have h₁ : (⌈‖v‖⌉₊:ℝ) ≤ 2 * ((j:ℝ)^P * a) := by
    have h₂ := (Nat.ceil_lt_add_one (norm_nonneg v)).le
    have h₃ : ‖v‖ ≤ a := le_max_left ..
    have h₄ := le_mul_of_one_le_left (zero_le_one.trans hh) (one_le_pow₀ h (n := P))
    linarith only [h₂,h₃,hh,h₄]
  have h₂ : (j:ℝ)^P ≤ 2 * ((j:ℝ)^P * a) :=
    (le_mul_of_one_le_right (by positivity) hh).trans
      (le_mul_of_one_le_left (mul_nonneg (by positivity) (zero_le_one.trans hh)) (by norm_num))
  rw [small,Nat.cast_mul,Nat.cast_max,Nat.cast_pow,Nat.cast_ofNat,pow_succ']
  refine (mul_le_mul_of_nonneg_left (max_le h₁ h₂) (by norm_num : (0:ℝ) ≤ 64)).trans ?_
  rw [← mul_assoc,mul_assoc (j:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hi])
    (mul_nonneg (by positivity) (zero_le_one.trans hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
