module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Strip.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
import Mathlib.Tactic.Abel

/-! Compare the actual canonical potential at its energy cutoff with the predicted one on a slightly larger retained support. -/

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

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : Letters A} (hz : ∀ S x, 0 < entries z S x) {X Z : Hilbert z}

theorem control (hk : 2 ≤ k) (hd : 0 < δ) (h : Source.Bound z k δ ε X) :
    NormLE z k ε X := by
  obtain ⟨w,hw,rfl⟩ := h
  simpa only [range_zero,sum_empty,sub_zero,Nat.cast_zero,mul_zero,neg_zero,
    Real.exp_zero,mul_one] using layers_tail hk hd (hw.mono (by omega) le_rfl le_rfl) 0

theorem tail (hk : 2 ≤ k) (hd : 0 < δ) (h : Decays z k δ D (canon hz X)) (r : ℕ) :
    NormLE z k (D*exp (-(δ*r))) (X - lo hz r X) := by
  have he := layers_tail hk hd h (r+1)
  have hsum : Feedback.summed z (canon hz X) = X := (canon_hasSum hz X hd hk h).tsum_eq
  rw [hsum,canon_sum] at he
  exact he.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ r)) hd.le))) h.nonneg)

theorem gap (hk : 2 ≤ k) (hd : 0 < δ) (h : Decays z k δ D (canon hz X))
    (he : Source.Bound z k δ ε (X-Z)) (hr : r ≤ s) :
    NormLE z k (D*exp (-(δ*r)) + D*exp (-(δ*r)) + ε) (lo hz r X - lo hz s Z) := by
  have hs := (tail hz hk hd h s).mono (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hd.le))) h.nonneg)
  have hf := ((hs.sub (tail hz hk hd h r) (by omega)).add
    ((control hk hd he).localize hz (by omega) s) (by omega))
  rw [map_sub] at hf
  convert hf using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel
end
