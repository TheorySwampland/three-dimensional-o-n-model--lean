module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Panel.Result
import Mathlib.Tactic.Positivity

/-! Fix the input moment before the layer decay and use one envelope through the whole finite order. Degree zero vanishes exactly. -/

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

open Filter MeasureTheory NonGaussian
local notation "Ω" => SpinConfiguration 2

def high (k r : ℕ) := (range (k+1)).sup fun i => level i r

theorem high_le (k r : ℕ) : r ≤ high k r :=
  (level_le k r).trans (le_sup (f := fun i => level i r) (mem_range_succ_iff.mpr le_rfl))

def price (k N : ℕ) (c L D ε : ℝ) :=
  ((box N).card+1:ℝ)*(ε + L*D^(k+1)*exp (-(c*N)))

theorem price_pos (k N : ℕ) (c : ℝ) {L : ℝ} (hL : 0 < L) (hD : 1 ≤ D)
    (hε : 0 ≤ ε) : 0 < price k N c L D ε := by
  have := zero_lt_one.trans_le hD
  unfold price
  positivity

theorem price_mono {a b L : ℝ} (ha : c ≤ a)
    (hb : 0 < b) (hL : b ≤ L) (hD : 1 ≤ D) (hε : 0 ≤ ε) (hn : n ≤ k) :
    (box N).card * (ε + b*D^(n+1)*exp (-(a*N))) ≤ price k N c L D ε := by
  have := zero_lt_one.trans_le hD
  have := hb.trans_le hL
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) (add_le_add le_rfl ?_)
    (by positivity) (by positivity)
  refine mul_le_mul (mul_le_mul hL (pow_le_pow_right₀ hD (Nat.succ_le_succ hn))
    (by positivity) (by positivity)) ?_ (by positivity) (by positivity)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))

def Dynamics {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ} {S : ℕ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (j : ℕ) (hh : Homogeneous (q j)) (ht : K.push (q j) = q (j+1))
    (Y : Jet.Field q) (F : Jet.Law A S) (k r : ℕ) (δ D ε : ℝ) :=
  ∀ i < k,
    Decays (q j) (high k r) δ D (Jet.layers hκ hq Y i j) ∧
    Decays (q (j+1)) r δ D (Jet.layers hκ hq Y i (j+1)) ∧
    Source.Bound (q (j+1)) r δ ε (Y i (j+1) -
      (advance hh (positive (hq j) hκ) ht (Y i j) +
        Feedback.summed (q (j+1)) (Jet.source hc hκ hq Y F i j).1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel
end
