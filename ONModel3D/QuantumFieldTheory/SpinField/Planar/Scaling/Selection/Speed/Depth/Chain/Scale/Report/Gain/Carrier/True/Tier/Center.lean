module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! The common likelihood window and centering preserve an exponential
budget. Centering each layer changes the summed vector by a single
constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Feedback (summed)
open Spin (wordMean)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k : ℕ} {d D D' C : ℝ} {f g : ∀ r, Word A r → ℝ}

theorem dominated (hf : Decays p k d D f) (hC : 0 ≤ C)
    (h : ∀ r, layer_size q k g r ≤ C*layer_size p k f r) : Decays q k d (C*D) g := by
  have hb (r : ℕ) : exp (d*r)*layer_size q k g r ≤ C*(exp (d*r)*layer_size p k f r) :=
    (mul_le_mul_of_nonneg_left (h r) (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)
  have hs := hf.summable.mul_left C
  have ht := hs.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg) hb
  refine ⟨ht,(ht.tsum_le_tsum hb hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.bound hC

theorem decays_sub (hk : 1 ≤ k) (hf : Decays p k d D f) (hg : Decays p k d D' g) :
    Decays p k d (D+D') (f-g) := by
  have h : Decays p k d D' (-g) := by
    simpa only [abs_neg,abs_one,one_mul,neg_one_smul] using hg.scale (-1)
  let F (i : Bool) := if i then f else -g
  let E (i : Bool) := if i then D else D'
  have hh (i : Bool) (_ : i ∈ univ) : Decays p k d (E i) (F i) := by
    cases i
    · exact h
    · exact hf
  simpa only [Fintype.sum_bool,sub_eq_add_neg] using! Decays.sum hh hk

theorem sharpen_decays (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (hk : 0 < k) (hf : Decays p k d D f) : Decays q k d (2*D) (sharpen p q f) := by
  refine dominated hf zero_le_two fun r => ?_
  have hl : 0 ≤ layer_size p k f r := lpNorm_nonneg
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (mul_nonneg zero_le_two hl) hk.ne').mp ?_
  rw [mul_pow,layer_size,← word_moment hq _ _ hk,← word_moment hp _ _ hk]
  exact (Interior.sharp_moment hp hq (box r) hk (f r)).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hk.ne') (UniqueCFT.Report.Law.mean_nonneg _ fun _ =>
      pow_nonneg (abs_nonneg _) _))

theorem variation_decays (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (hk : 0 < k) (hf : Decays p k d D f) (hg : Decays q k d D' g) :
    Decays q k d (2*D+D') (Relative.variation p q f g) :=
  decays_sub hk (sharpen_decays hp hq hk hf) hg

/-- Center every word before taking the sum of the layers. -/
def zeroMean (p : Letters A) (f : ∀ r, Word A r → ℝ) (r : ℕ) (y : Word A r) : ℝ :=
  f r y - wordMean p r (f r)

theorem zeroMean_mean (p : Letters A) (f : ∀ r, Word A r → ℝ) (r : ℕ) :
    wordMean p r (zeroMean p f r) = 0 := by
  unfold wordMean zeroMean
  rw [integral_sub (Spin.word_function_integrable p (f r)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  exact sub_self _

theorem zeroMean_decays (hk : 0 < k) (hf : Decays p k d D f) :
    Decays p k d (D+D) (zeroMean p f) := by
  let u := fun r (_ : Word A r) => wordMean p r (f r)
  have hu : Decays p k d D u := by
    rw [← one_mul D]
    refine dominated hf zero_le_one fun r => ?_
    rw [one_mul,layer_size]
    refine le_trans (b := |wordMean p r (f r)|) ?_ (Spin.mean_moment (f r) hk)
    refine (pow_le_pow_iff_left₀ lpNorm_nonneg (abs_nonneg _) hk.ne').mp ?_
    rw [Spin.expand_power _ hk]
    simp only [u,integral_const,probReal_univ,one_smul,le_refl]
  exact decays_sub hk hf hu

theorem zeroMean_sum (hd : 0 < d) (hk : 1 ≤ k) (hf : Decays p (2*k) d D f) :
    ∃ c : ℝ, summed p f - summed p (zeroMean p f) = c • (Hilbert.tests p).one := by
  let m (r : ℕ) := wordMean p r (f r)
  have hm : Summable m := by
    refine Summable.of_norm_bounded hf.summable fun r => ?_
    rw [Real.norm_eq_abs]
    exact (Spin.mean_moment (f r) (by omega : 0 < 2*k)).trans
      (le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp (by positivity)))
  have he := (Transport.summed_hasSum hd hk hf).sub
    (Transport.summed_hasSum hd hk (zeroMean_decays (by omega) hf))
  refine ⟨∑' r, m r,he.unique ?_⟩
  refine (hm.hasSum.smul_const (Hilbert.tests p).one).congr_fun fun r => ?_
  symm
  change m r • (Hilbert.tests p).one = (Hilbert.tests p).expand (box r) (f r) -
    (Hilbert.tests p).expand (box r) (zeroMean p f r)
  rw [← Feedback.expand_one p (box r),← Meet.Correction.expand_apply,← Meet.Correction.expand_apply,
    ← Meet.Correction.expand_apply,← map_smul,← map_sub]
  exact congrArg _ (funext fun y => by simp [m,zeroMean])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
