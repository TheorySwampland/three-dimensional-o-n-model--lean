module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Panel.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Strip.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use one rate and one polynomial amplitude for the two radii and the two separate errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Meet.Reading (Hilbert positive)
open Tier (lo)
open Update.Ring (Step)
open Strip (includeTest halfway)
open StatisticalMechanics (move)
open PowerSeries (coeff logOf)

variable {ε : ℝ}

variable {a b L : ℝ}

theorem compare_rate (h : 0 < a) (hb : a ≤ b) (hN : N ≤ 32*r) :
    exp (-(b*r)) ≤ exp (-(a/32*N)) := by
  have ht : (N:ℝ) ≤ 32*(r:ℝ) := by exact_mod_cast hN
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ a/32)).trans
    ((le_of_eq (by ring : a/32*(32*(r:ℝ)) = a*r)).trans
      (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))

theorem estimate (hD : 1 ≤ D) (hL : 0 < L) (hc : 0 < c)
    (hc₀ : c ≤ δ) (hc₁ : c ≤ a) (hc₂ : c ≤ b)
    (hN : N ≤ 32*(N/16)) (hs : N/16 ≤ s) :
    D*exp (-(δ*↑(N/16:ℕ))) + D*exp (-(δ*↑(N/16:ℕ))) + ε +
      L * D^(n+1)*exp (-(a*s)) + Strip.gain n * D^(n+1)*exp (-(b*s)) ≤
      ε + ((2+L+Strip.gain n) * D^(n+1))*exp (-(c/32*N)) := by
  have h := zero_lt_one.trans_le hD
  have hg := Strip.gain_pos n
  have ht := hN.trans (Nat.mul_le_mul_left 32 hs)
  have h₀ := mul_le_mul (le_self_pow₀ hD (Nat.succ_ne_zero n))
    (compare_rate hc hc₀ hN) (Real.exp_pos _).le (pow_pos h _).le
  have h₁ := mul_le_mul_of_nonneg_left (compare_rate hc hc₁ ht)
    (by positivity : 0 ≤ L*D^(n+1))
  have h₂ := mul_le_mul_of_nonneg_left (compare_rate hc hc₂ ht)
    (by positivity : 0 ≤ Strip.gain n*D^(n+1))
  rw [Nat.succ_eq_add_one] at h₀
  exact (add_le_add (add_le_add (add_le_add (add_le_add h₀ h₀) le_rfl) h₁) h₂).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel
end
