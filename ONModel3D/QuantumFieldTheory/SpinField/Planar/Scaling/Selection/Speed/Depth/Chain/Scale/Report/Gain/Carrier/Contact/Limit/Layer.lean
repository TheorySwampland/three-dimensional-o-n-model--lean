module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential budgets pass to the limit of the letter laws. If the
layers converge word by word, then the vectors have the limit given by
the limiting layers. With a budget in every moment this limit is a
regular test, and its polynomial price is bounded by the budget. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory Reference
open Feedback (summed cutoff cutoff_error layer_norm)
open Meet.Reading (Hilbert cubes)
open Meet.Reading.Orbit (source)
open Meet.Taylor (table)
open Real (exp)
open Recovery.Letter (Word)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}
    {f : ι → ∀ r, Word A r → ℝ} {g : ∀ r, Word A r → ℝ} {k : ℕ} {d D : ℝ}

theorem size_tendsto (hp : Words l p q) (h₀ : ∀ i S x, 0 < entries (p i) S x)
    (h₁ : ∀ S x, 0 < entries q S x) (hk : 0 < k) (r : ℕ)
    (hg : ∀ y, Tendsto (fun i => f i r y) l (𝓝 (g r y))) :
    Tendsto (fun i => layer_size (p i) k (f i) r) l (𝓝 (layer_size q k g r)) := by
  have hs {u : Letters A} (hu : ∀ S x, 0 < entries u S x) (a : ∀ r, Word A r → ℝ) :
      layer_size u k a r = (∑ x, entries u (box r) x * |a r x|^k)^((k:ℝ)⁻¹) := by
    have h := word_moment hu (box r) (a r) hk
    change (∑ x, entries u (box r) x * |a r x|^k) = layer_size u k a r ^ k at h
    rw [h]
    exact (Real.pow_rpow_inv_natCast lpNorm_nonneg hk.ne').symm
  simp only [hs h₁,fun i => hs (h₀ i) (f i)]
  exact (Real.continuousAt_rpow_const _ _ (.inr (by positivity))).tendsto.comp
    (tendsto_finsetSum _ fun x _ => (hp (box r) x).mul ((hg x).abs.pow k))

theorem decays_limit [l.NeBot] (hp : Words l p q) (h₀ : ∀ i S x, 0 < entries (p i) S x)
    (h₁ : ∀ S x, 0 < entries q S x) (hk : 0 < k) (hf : ∀ᶠ i in l, Decays (p i) k d D (f i))
    (hg : ∀ r y, Tendsto (fun i => f i r y) l (𝓝 (g r y))) : Decays q k d D g := by
  have hz (r : ℕ) : 0 ≤ exp (d*(r:ℝ)) * layer_size q k g r :=
    mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg
  have hs (n : ℕ) : ∑ r ∈ range n, exp (d*(r:ℝ)) * layer_size q k g r ≤ D := by
    refine le_of_tendsto (tendsto_finsetSum (range n) fun r _ =>
      (size_tendsto hp h₀ h₁ hk r (hg r)).const_mul (exp (d*(r:ℝ)))) ?_
    filter_upwards [hf] with i hi
    exact (hi.summable.sum_le_tsum _ fun r _ =>
      mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg).trans hi.bound
  exact ⟨summable_of_sum_range_le hz hs,Real.tsum_le_of_sum_range_le hz hs⟩

/-- The vector of the limiting layers. -/
theorem follows_layers [l.NeBot] (hp : Words l p q) (h₀ : ∀ i S x, 0 < entries (p i) S x)
    (h₁ : ∀ S x, 0 < entries q S x) (hk : 1 ≤ k) (hd : 0 < d)
    (hf : ∀ᶠ i in l, Decays (p i) (2*k) d D (f i))
    (hg : ∀ r y, Tendsto (fun i => f i r y) l (𝓝 (g r y))) :
    Follows l p q (fun i => summed (p i) (f i)) (summed q g) := by
  have hq := decays_limit hp h₀ h₁ (by omega : 0 < 2*k) hf hg
  refine Follows.of_close fun ε hε => ?_
  have ht : Tendsto (fun n : ℕ => D*exp (-(d*(n+1:ℕ)))) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun n : ℕ => d*((n+1 : ℕ):ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hd
    simpa only [mul_zero,Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₂).const_mul D
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
  have hn' : D*exp (-(d*((16*n)/16+1 : ℕ))) ≤ ε := by
    rw [Nat.mul_div_cancel_left n (by norm_num)]
    exact hn.le
  refine ⟨fun i => cutoff (p i) (f i) (16*n),cutoff q g (16*n),?_,?_,
    (cutoff_error hd hk hq (16*n)).trans hn'⟩
  · exact Follows.sum _ fun r _ => follows_expand (hg r)
  · filter_upwards [hf] with i hi
    exact (cutoff_error hd hk hi (16*n)).trans hn'

variable [Nonempty A] {m : ℕ} {K : Channel (width m) A} (hk' : K.push q = q)

private theorem local_layer (r : ℕ) :
    (source hk').localize (cubes.box (r+1)) ((Hilbert.tests q).expand (box r) (g r)) =
      (Hilbert.tests q).expand (box r) (g r) :=
  (source hk').localize_expand (S := box r) (T := cubes.box (r+1)) subset_rfl _

private theorem weighted {d : ℝ} (hd : 0 < d) (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ r : ℕ, ((r:ℝ)+2)^j ≤ C*exp (d*r) := by
  have h : Tendsto (fun r : ℕ => ((r:ℝ)+2)^j * exp (-(d*r))) atTop (𝓝 0) := by
    have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      ((tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hd)
    have h₂ := h₁.const_mul ((d^j)⁻¹*exp (2*d))
    rw [mul_zero] at h₂
    refine h₂.congr fun r => ?_
    simp only [Function.comp_apply]
    rw [mul_pow,show -(d*((r:ℝ)+2)) = -(d*r) + -(2*d) by ring,Real.exp_add]
    have h₃ : exp (2*d)*exp (-(2*d)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = ((d^j)⁻¹*d^j)*(exp (2*d)*exp (-(2*d)))*(((r:ℝ)+2)^j*exp (-(d*r))) := by ring
      _ = _ := by rw [h₃,inv_mul_cancel₀ (pow_pos hd j).ne',one_mul,one_mul]
  obtain ⟨C,hC⟩ := h.bddAbove_range
  refine ⟨max C 0,le_max_right _ _,fun r => ?_⟩
  have h₁ : ((r:ℝ)+2)^j * exp (-(d*r)) ≤ max C 0 := (hC ⟨r,rfl⟩).trans (le_max_left _ _)
  rwa [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at h₁

/-- Layers with a budget in every moment add up to a regular test. -/
theorem regular_layers {D : ℕ → ℝ} {d : ℕ → ℝ} (hg : ∀ k, 0 < k → 0 < d k ∧ Decays q (2*k) (d k) (D k) g) :
    summed q g ∈ regular hk' := by
  let F (r : ℕ) := (Hilbert.tests q).expand (box r) (g r)
  have h₁ := hg 1 one_pos
  have hn (r : ℕ) : ‖F r‖ ≤ layer_size q 2 g r := layer_norm le_rfl r
  have hs : Summable fun r => ‖F r‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => (hn r).trans ?_) h₁.2.summable
    exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp (by have := h₁.1; positivity))
  refine ⟨Meet.Restart.Layer.rapid_series hk' (F := F) (N := fun r => r+1) (local_layer hk') hs fun j => ?_,
    fun k => ?_⟩
  · obtain ⟨C,hC,hc⟩ := weighted h₁.1 j
    refine Summable.of_nonneg_of_le (fun r => mul_nonneg (zero_le_one.trans
      (Meet.Reading.Orbit.weight_one ..)) (norm_nonneg _)) (fun r => ?_) (h₁.2.summable.mul_left C)
    rw [← mul_assoc]
    refine mul_le_mul ?_ (hn r) (norm_nonneg _) (by positivity)
    refine le_trans (le_of_eq ?_) (hc r)
    change (((r+1 : ℕ):ℝ)+1)^j = _
    push_cast
    ring
  · have h₂ := hg (k+1) (Nat.succ_pos k)
    have hm := (Meet.Restart.Layer.series_lp (F := F) (p := 2*(k+1)) (by omega) hs.of_norm (fun r => ?_)
      ?_).1
    · exact hm.mono_exponent (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
    · refine MemLp.of_bound (Lp.memLp _).aestronglyMeasurable (∑ x, ‖g r x‖) ?_
      filter_upwards [Meet.Terminal.evaluate_word q (box r) (g r)] with w hw
      rw [hw]
      exact single_le_sum (f := fun y => ‖g r y‖) (fun _ _ => norm_nonneg _) (mem_univ _)
    · refine Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) (fun r => ?_) h₂.2.summable
      exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp (by have := h₂.1; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
