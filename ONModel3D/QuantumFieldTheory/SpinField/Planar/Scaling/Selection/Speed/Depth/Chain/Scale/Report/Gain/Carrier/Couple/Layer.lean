module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! Finite sums and comparison of exponentially decaying layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Carrier.Feedback (summed)
open Carrier.Transport (expand_memLp summed_hasSum)
open Meet.Reading (Hilbert)
open Meet.Restart
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k k' : ℕ} {d d' D D' : ℝ}

theorem Decays.mono {f : ∀ r, Word A r → ℝ} (hf : Decays p k d D f) (hk : k' ≤ k)
    (hd : d' ≤ d) (hD : D ≤ D') : Decays p k' d' D' f := by
  have hle (r : ℕ) : exp (d'*(r:ℝ))*layer_size p k' f r ≤ exp (d*(r:ℝ))*layer_size p k f r := by
    refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_
      lpNorm_nonneg (Real.exp_pos _).le
    rw [layer_size,layer_size,← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (expand_memLp p (box r) (f r) k).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hk))
  have hs : Summable fun r : ℕ => exp (d'*(r:ℝ))*layer_size p k' f r :=
    hf.summable.of_nonneg_of_le (fun r => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg) hle
  exact ⟨hs,(hs.tsum_le_tsum hle hf.summable).trans (hf.bound.trans hD)⟩

private theorem layer_sum {I : Type} (S : Finset I) (f : I → ∀ r, Word A r → ℝ) (hk : 1 ≤ k)
    (r : ℕ) : layer_size p k (∑ i ∈ S, f i) r ≤ ∑ i ∈ S, layer_size p k (f i) r := by
  let F (i : I) : Hilbert p := (Hilbert.tests p).expand (box r) (f i r)
  have he : (Hilbert.tests p).expand (box r) ((∑ i ∈ S, f i) r) = ∑ i ∈ S, F i := by
    simp only [F,Finset.sum_apply,← Meet.Correction.expand_apply,map_sum]
  have hF (i : I) (_ : i ∈ S) : MemLp (F i) k p.toMeasure := expand_memLp p (box r) (f i r) k
  have h := Layer.finite_lp S F hk hF
  unfold layer_size
  rw [he]
  exact h

theorem Decays.sum {I : Type} {S : Finset I} {f : I → ∀ r, Word A r → ℝ} {D : I → ℝ}
    (hf : ∀ i ∈ S, Decays p k d (D i) (f i)) (hk : 1 ≤ k) :
    Decays p k d (∑ i ∈ S, D i) (∑ i ∈ S, f i) := by
  have hle (r : ℕ) : exp (d*(r:ℝ))*layer_size p k (∑ i ∈ S, f i) r ≤
      ∑ i ∈ S, exp (d*(r:ℝ))*layer_size p k (f i) r := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (layer_sum S f hk r) (Real.exp_pos _).le
  have hs := summable_sum fun i hi => (hf i hi).summable
  have hs' : Summable fun r : ℕ => exp (d*(r:ℝ))*layer_size p k (∑ i ∈ S, f i) r :=
    hs.of_nonneg_of_le (fun r => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg) hle
  refine ⟨hs',(hs'.tsum_le_tsum hle hs).trans ?_⟩
  rw [Summable.tsum_finsetSum fun i hi => (hf i hi).summable]
  exact sum_le_sum fun i hi => (hf i hi).bound

theorem summed_sum {I : Type} {S : Finset I} {f : I → ∀ r, Word A r → ℝ} {D : I → ℝ}
    (hf : ∀ i ∈ S, Decays p (2*k) d (D i) (f i)) (hd : 0 < d) (hk : 1 ≤ k) :
    summed p (∑ i ∈ S, f i) = ∑ i ∈ S, summed p (f i) := by
  refine HasSum.tsum_eq (f := fun l => (Hilbert.tests p).expand (box l) ((∑ i ∈ S, f i) l)) ?_
  refine (hasSum_sum fun i hi => summed_hasSum hd hk (hf i hi)).congr_fun fun l => ?_
  simp only [Finset.sum_apply,← Meet.Correction.expand_apply,map_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
