module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Limit.Approximation

/-! A continuous cutoff of a finite shell report remains measurable in the
open annulus. The weak input is common to all the retained reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Adjacent

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
  {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {r a B d : ℝ}

open Planar.Recovery.Strong.Magnetic (info evaluate)
open Recovery.Cell (Row)
open Recovery.Prediction (row)
open Barrier.Limit (response_test score perturb score_eq)

open Recovery.Limit (weight_nonneg continuous_weight locally_constant cut cut_mem cut_cont
  loss loss_limit loss_cont loss_le)

theorem cutoff (hS : IsRawField S) {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    {b : ℕ → Recovery.Cut} (hb : Recovery.Block.Generates (shell r) Q b)
    {j : ℕ} (g : Row j → ℝ) (hg : ∀ x, |g x| ≤ 1) (hd : 0 < d) :
    ∃ Y : Bond.Test, Germ r (probe Q Y) ∧ (∀ ω, |Y ω| ≤ 1) ∧ ∀ᶠ i in atTop,
      (∫ σ, |g (row b j S z (a i) σ) - Y ((z (a i)).val • S (a i) σ)| ∂ν.toMeasure) ≤ d := by
  let R := Recovery.Limit.weight b j
  let G := fun ω => g (Recovery.Cell.read b j ω)
  have hc : Continuous R := continuous_weight b j
  have hr : ∀ ω, 0 ≤ R ω := weight_nonneg b j
  have hG : ∀ ω, ‖G ω‖ ≤ 1 := fun _ => (Real.norm_eq_abs _).trans_le (hg _)
  have hcont : ∀ ω, 0 < R ω → ContinuousAt G ω :=
    fun _ hw => ((locally_constant hw).fun_comp g).continuousAt
  obtain ⟨n,hn⟩ := ((loss_limit hc hr (Recovery.Block.Limit.weight_pos hb j)
    zero_le_one).eventually_lt_const hd).exists
  have hy (ω) : ‖cut R n ω * G ω‖ ≤ 1 := by
    rw [norm_mul,Real.norm_of_nonneg (cut_mem hr n ω).1]
    exact (mul_le_of_le_one_right (cut_mem hr n ω).1 (hG ω)).trans (cut_mem hr n ω).2
  have hw : Continuous fun ω => cut R n ω * G ω := by
    have ht : Continuous (cut R n) := cut_cont hc n
    refine continuous_iff_continuousAt.mpr fun ω => ?_
    rcases (hr ω).eq_or_lt with hz | hp
    · have he : cut R n ω = 0 := by simp [cut,← hz]
      change Tendsto _ (𝓝 ω) (𝓝 (cut R n ω * G ω))
      rw [he,zero_mul]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun η => ?_) (he ▸ ht.tendsto ω)
      rw [norm_mul,Real.norm_of_nonneg (cut_mem hr n η).1]
      exact mul_le_of_le_one_right (cut_mem hr n η).1 (hG η)
    exact ht.continuousAt.mul (hcont ω hp)
  let Y : Bond.Test := BoundedContinuousFunction.ofNormedAddCommGroup _ hw 1 hy
  have he (ω) : |Y ω| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le (hy ω)
  refine ⟨Y,?_,he,?_⟩
  · have hm : Measurable[info (shell r)] Y := by
      let _ : MeasurableSpace (Field 2) := info (shell r)
      have hr' : Measurable R :=
        Finset.measurable_prod _ fun i _ =>
          ((evaluate (hb.1 i.val).1.1 (hb.1 i.val).1.2).sub_const _).abs
      have hg' : Measurable G := (measurable_of_finite g).comp
        (Measurable.of_eval fun k => (measurable_pi_apply k.val).comp
          (Recovery.Block.Magnetic.measurable_bits hb))
      exact (measurable_const.min (measurable_const.mul hr')).mul hg'
    have hY : MemLp Y 2 Q.toMeasure := MemLp.of_bound Y.continuous.measurable.aestronglyMeasurable
      1 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (he ω))
    exact ⟨Y,hm,hY,rfl⟩
  have ht := Recovery.Block.Limit.lattice_integral hS hl hb (j := j) (loss_cont hc 1 n).measurable
    (fun _ _ => (loss_cont hc 1 n).continuousAt) zero_le_one (loss_le hr zero_le_one n)
  filter_upwards [ht.eventually_lt_const hn] with i hi
  refine le_trans ?_ hi.le
  have hX := response_test hS b z (a i) g hg
  have hY : Gap.Report.Test Y 1 := ⟨Y.continuous.measurable,he⟩
  have hZ := hY.comp (lattice_scaled hS z (a i)).1
  have hp : Gap.Report.Test (loss R 1 n) 1 := ⟨(loss_cont hc 1 n).measurable,
    fun ω => (Real.norm_eq_abs _).symm.trans_le (loss_le hr zero_le_one n ω)⟩
  refine integral_mono ((hX.integrable _).sub (hZ.integrable _)).abs
    ((hp.comp (lattice_scaled hS z (a i)).1).integrable _) fun σ => ?_
  let ω := (z (a i)).val • S (a i) σ
  change |G ω - cut R n ω * G ω| ≤ (1 - cut R n ω) * 1
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cut_mem hr n ω).2)]
  exact mul_le_mul_of_nonneg_left (hg _) (sub_nonneg.mpr (cut_mem hr n ω).2)

variable {b : ℕ → Recovery.Cut}
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : l ≤ atTop) (hX : ∀ᶠ i in l, Gap.Report.Test (X i) 1)
    (hw : Weak hS f hu l (fun i => vector ν (X i)) w)
    include hl hk hX hw

theorem score_sample (Y : Bond.Test) (ho : Germ r (probe Q Y)) (hY : ∀ ω, |Y ω| ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ i in l, (∫ σ, score (X i) (sample ν hS f (reciprocal (u i) (hu i)) Y) σ ∂ν.toMeasure)
      ≤ ‖Collar.project r w‖^2 + d := by
  have ht := ((hw Y).const_mul 2).sub ((tendsto_read_sq ν hS f hl Y).mono_left hk)
  have he := ht.eventually_lt_const ((Collar.score (v := w) ho).trans_lt (lt_add_of_pos_right _ hd))
  filter_upwards [he,hX] with i hi hi'
  let Z := sample ν hS f (reciprocal (u i) (hu i)) Y
  have hZ : Gap.Report.Test Z 1 := ⟨Z.continuous.measurable,fun _ => hY _⟩
  rw [score_eq ν.toMeasure hi' hZ]
  rw [real_inner_comm,← real_inner_self_eq_norm_sq,vector,read,
    ContinuousMap.inner_toLp,ContinuousMap.inner_toLp] at hi
  simp only [starRingEnd_apply,star_trivial] at hi
  exact hi.le

variable (hb : Recovery.Block.Generates (shell r) Q b)
include hb

theorem score_fixed {j : ℕ} (g : Row j → ℝ) (hg : ∀ x, |g x| ≤ 1) (hd : 0 < d) :
    ∀ᶠ i in l, (∫ σ, score (X i)
      (g ∘ row b j S (probeUnit ν S f) (reciprocal (u i) (hu i))) σ ∂ν.toMeasure) ≤ ‖Collar.project r w‖^2 + d := by
  obtain ⟨Y,ho,hY,he⟩ := cutoff hS hl hb g hg (by positivity : 0 < d/2/(2*(1:ℝ)+2))
  filter_upwards [hX, Filter.Eventually.filter_mono hk he, score_sample hl hk hX hw Y ho hY (half_pos hd)]
    with i hi hj ha
  let Z := sample ν hS f (reciprocal (u i) (hu i)) Y
  have hZ : Gap.Report.Test Z 1 := ⟨Z.continuous.measurable,fun _ => hY _⟩
  exact perturb ν.toMeasure zero_le_one hi (response_test hS b (probeUnit ν S f) (reciprocal (u i) (hu i)) g hg) hZ hj ha

theorem score_uniform (j : ℕ) (hd : 0 < d) :
    ∀ᶠ i in l, ∀ g : Row j → ℝ, (∀ x, |g x| ≤ 1) →
      (∫ σ, score (X i)
        (g ∘ row b j S (probeUnit ν S f) (reciprocal (u i) (hu i))) σ ∂ν.toMeasure) ≤ ‖Collar.project r w‖^2 + d := by
  let e := d / 2 / (2 * (1:ℝ) + 2)
  have he : 0 < e := by unfold e; positivity
  let K := Set.Icc (-1 : Row j → ℝ) 1
  have hK : IsCompact K := isCompact_Icc
  have hu' (g : Row j → ℝ) : g ∈ K ↔ ∀ x, |g x| ≤ 1 :=
    ⟨fun h x => abs_le.mpr ⟨h.1 x, h.2 x⟩, fun h =>
      ⟨fun x => (abs_le.mp (h x)).1, fun x => (abs_le.mp (h x)).2⟩⟩
  obtain ⟨T,ht,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded e he
  filter_upwards [hX,(eventually_all_finite hfin).mpr fun v hv =>
    score_fixed hl hk hX hw hb v ((hu' v).mp (ht hv)) (half_pos hd)] with i hi hj g hg
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hcover ((hu' g).mpr hg))
  obtain ⟨hv,hdist⟩ := Set.mem_iUnion.mp hv
  let a := reciprocal (u i) (hu i)
  have hG := response_test hS b (probeUnit ν S f) a g hg
  have hH := response_test hS b (probeUnit ν S f) a v ((hu' v).mp (ht hv))
  refine perturb ν.toMeasure zero_le_one hi hG hH ?_ (hj v hv)
  have hdiff (x : Row j) : |g x - v x| ≤ e := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist g v x).trans (Metric.mem_ball.mp hdist).le
  refine (le_abs_self _).trans (Gap.Report.Test.mean ?_ ν.toMeasure)
  exact ⟨(hG.1.sub hH.1).abs, fun σ => (abs_abs _).trans_le (hdiff (row b j S (probeUnit ν S f) a σ))⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Adjacent
end
