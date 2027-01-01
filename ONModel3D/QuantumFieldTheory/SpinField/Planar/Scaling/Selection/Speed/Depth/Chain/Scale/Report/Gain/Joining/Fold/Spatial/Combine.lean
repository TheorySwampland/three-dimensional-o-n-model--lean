module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Reported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Scope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common spatial rate bounds the ordinary and all strict degree changes.
Each one-step price is dominated on the entire horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open WordJet PowerSeries
open Meet.Reading (positive)
open Update.Power (Pair)
open Marginal.Grade (mean quotient)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open UniqueCFT.Report (Law)

variable {s : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

open MeasureTheory NonGaussian Filter
open Chain.Scale.Report.Gain.Temporal (Realized)
open Update.Ring (Step)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

open Meet.Green (discount discount_pos)
variable {κ : ℝ} {q : ℕ → Letters A} (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (i : ℕ) (y : ℕ → Pair A s) {M L : ℕ} {γ e : ℝ}

local notation "U" => coefficient hc (positive (hq i) hκ) y

theorem combine_rates (hB : 0 < B) (hC : 0 < C) (hγ : 0 < γ)
    (hi : i < 2*L) (hn : n ≤ M) (hm : M ≤ N) (hP : P*(1+n) ≤ M)
    (h₀ : Move (U 0) (q i) (q (i+1)) (le_refl M) hm (2*r) r (2*r) r 1 (C*exp (-(e*M))))
    (h : ∀ d ≤ k, Paid (q i) (q (i+1)) (2*r) R a P c
      (B*discount γ ((i:ℤ)-L)) (U d)) :
    Rates (q i) (q (i+1)) U hn hm k R r (bill (1+B+C) a γ L N)
      (exp (-(min c e*M))) := by
  have hD : B ≤ 1+B+C := by linarith
  have ht := bill_discount hi hγ.le hB.le hD a N
  have hc' : C ≤ bill (1+B+C) a γ L N :=
    (show C ≤ 1+B+C by linarith).trans (bill_le (by positivity) hγ.le _ _ _)
  have hb := mul_pos hB (discount_pos γ ((i:ℤ)-L))
  have hb' : B*discount γ ((i:ℤ)-L) ≤ bill (1+B+C) a γ L N :=
    (le_mul_of_one_le_right hb.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg N)))).trans ht
  refine ⟨h₀.mono le_rfl (mul_le_mul hc' ?_ (exp_pos _).le (hC.le.trans hc')),?_⟩
  · exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right ..)
      (Nat.cast_nonneg M)))
  intro d hd
  refine (paid_move (h d hd) hb.le (by omega) hP
    (respects hc _ y d (hn.trans hm))).mono ht
      (mul_le_mul hb' ?_ (exp_pos _).le (hb.le.trans hb'))
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..)
    (Nat.cast_nonneg M)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
