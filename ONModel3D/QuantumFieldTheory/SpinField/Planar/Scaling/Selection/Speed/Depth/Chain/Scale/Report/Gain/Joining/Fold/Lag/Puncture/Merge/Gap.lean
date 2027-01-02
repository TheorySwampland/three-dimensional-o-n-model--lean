module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Thickness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose both rounded radii after the required separation factor. The exponential lower bound on the ruler pays for the polynomial floor even at zero displacement. -/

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

theorem gap (hδ : 0 < δ) (hC : 1 ≤ C) (hD : 1 ≤ D) (P : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ d : ℕ, exp (δ*j) ≤ d → ∀ v : Site, 256*C*D*‖v‖ ≤ d →
      D*(small P j v:ℝ) ≤ large C d ∧ 0 < large C d ∧ (d:ℝ) ≤ 2*C*large C d := by
  filter_upwards [Relay.Clock.polynomial hδ (256*C*D) P,eventually_ge_atTop 1]
    with j hj hj₀ d hd v hv
  have hp := hj.trans hd
  have hc := zero_lt_one.trans_le hC
  have he := zero_lt_one.trans_le hD
  have h₀ : (256:ℝ)*C*D ≤ d :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr hj₀)
      (n := P))).trans hp
  have h₁ : 128*C*D*(⌈‖v‖⌉₊:ℝ) ≤ d := by
    have hh := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (norm_nonneg v)).le
      (show 0 ≤ 128*C*D by positivity)
    linarith only [hv,h₀,hh]
  have h₂ : 2*(D*(small P j v:ℝ)) ≤ (d:ℝ)/C := by
    apply (le_div_iff₀ hc).mpr
    rw [small,Nat.cast_mul,Nat.cast_max,Nat.cast_pow,Nat.cast_ofNat]
    rcases le_total (⌈‖v‖⌉₊:ℝ) ((j:ℝ)^P) with h | h
    · rw [max_eq_right h]
      linarith only [hp,Nat.cast_nonneg (α := ℝ) d]
    rw [max_eq_left h]
    linarith only [h₁]
  have h₃ : (d:ℝ)/C < (large C d:ℝ)+1 := Nat.lt_floor_add_one _
  have h₄ : 1 ≤ D*(small P j v:ℝ) :=
    one_le_mul_of_one_le_of_one_le hD (Nat.one_le_cast.mpr
      ((one_le_pow₀ hj₀).trans (small_lower P j v)))
  have h₅ : D*(small P j v:ℝ) ≤ large C d := by linarith only [h₂,h₃,h₄]
  refine ⟨h₅,Nat.one_le_cast.mp (h₄.trans h₅),?_⟩
  rw [mul_right_comm 2]
  exact (div_le_iff₀ hc).mp (by linarith only [h₃,h₄,h₅])

theorem large_le (hC : 1 ≤ C) (d : ℕ) : large C d ≤ d := by
  have h := zero_lt_one.trans_le hC
  exact (Nat.cast_le (α := ℝ)).mp
    ((Nat.floor_le (div_nonneg (Nat.cast_nonneg _) h.le)).trans
      (div_le_self (Nat.cast_nonneg _) hC))

theorem outer_le (hC : (g:ℝ) ≤ C) (hc : 0 < C) (d : ℕ) :
    (g:ℝ)*large C d ≤ d := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)).trans
    ((le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hc.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
