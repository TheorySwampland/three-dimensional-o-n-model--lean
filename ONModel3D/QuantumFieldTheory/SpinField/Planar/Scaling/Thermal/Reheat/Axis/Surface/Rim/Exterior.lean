module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Spacetime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Average
import Mathlib.Tactic.Linarith

/-! The free state equals the pure plus state throughout the band.
Consequently the information of a fixed record about its exterior
vanishes at every fixed temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim

open Filter MeasureTheory Set StatisticalMechanics PhaseDiagram Function
open scoped Topology
open UniqueCFT.Entropy
open UniqueCFT.Entropy renaming weight → bitMass
open Equator.Plane (Bit data place block)
open Equator.Plane.Tail (Bound quota)
open Equator.Plane.Bridge (Row Config hit area measurable_hit row_weight place_inj)
open Equator.Loop.Probe.Straight.Side.Exterior (Spatial drift restricted local_event)

variable {β : ℝ} {ν : ProbabilityMeasure Config} {s t : Finset Bit}

private theorem outer (hg : IsGibbsState β ν) (x : Row s)
    (F : C(Config, ℝ)) (r : ℕ)
    (hF : ∀ z : Row t, (∫ σ in hit z, F σ ∂ν.toMeasure) = jointWeight (data ν) x z)
    (ht : Disjoint (area t) (box r)) :
    drift (data ν) x t ≤
      ∫ σ, |resample β (box r) F σ - bitMass (data ν) x| ∂ν.toMeasure := by
  let G := fun σ => resample β (box r) F σ - bitMass (data ν) x
  have hi : Integrable G ν.toMeasure :=
    ((continuous_resample _ _ F).sub continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp : (univ : Set Config) = ⋃ z : Row t, hit z := by
    exact Set.eq_univ_of_forall (fun σ => mem_iUnion.mpr
      ⟨UniqueCFT.Entropy.readPattern t (Equator.Plane.word σ), rfl⟩) |>.symm
  have hd : Pairwise (Disjoint on fun z : Row t => hit z) := by
    intro z y hne
    exact Set.disjoint_left.mpr fun σ hz hy =>
      hne (Eq.trans (show UniqueCFT.Entropy.readPattern t (Equator.Plane.word σ) = z from hz).symm hy)
  rw [← setIntegral_univ, hp, integral_iUnion_fintype measurable_hit hd
    (fun _ => hi.abs.integrableOn)]
  refine Finset.sum_le_sum fun z _ => ?_
  have hf := restricted hg z ht F.continuous.measurable
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [integral_updateLaw] at hf
  rw [← hF, hf, show bitMass (data ν) z = ν.toMeasure.real (hit z) from row_weight ν z, mul_comm, ← smul_eq_mul,
    ← setIntegral_const, ← integral_sub
      ((continuous_resample _ _ F).integrable_of_hasCompactSupport
        (.of_compactSpace _)).integrableOn (integrable_const _)]
  exact abs_integral_le_integral_abs

theorem spatial (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν) : Spatial (data ν) := by
  intro s x ε hε
  obtain ⟨F,hF,hz⟩ := local_event hg x
  obtain ⟨r,hr⟩ := Stiffness.Window.exists_resample_near hp hg F hε
  rw [hF] at hr
  let D := box r ∪ area s
  refine ⟨D.preimage place place_inj.injOn, fun t ht => ?_⟩
  have hd : Disjoint (area t) D := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ht j hj (Finset.mem_preimage.mpr hi')
  exact (outer hg x (observe F) r (hz (hd.mono_right Finset.subset_union_right))
    (hd.mono_right Finset.subset_union_left)).trans hr

theorem bit_decay (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν) (hν : IsFreeBoundaryState β ν) :
    ExteriorDecay (regionEntropy (data ν)) :=
  ((spatial hp hg).decouples (Equator.Plane.Weight.free_pair hν)).decay

private theorem fine (h : Bound (data ν) β) {A B : Finset Sweep.Site}
    (hA : A ⊆ B) {k m : ℕ} (hk : k ≤ m) :
    |regionEntropy (data ν) (block m B \ block k A) -
      regionEntropy (data ν) (block m (B \ A))| ≤ quota β A k := by
  have hd : Disjoint (block m (B \ A)) (block m A \ block k A) :=
    (Equator.Plane.block_disjoint m disjoint_sdiff_self_left).mono_right Finset.sdiff_subset
  have hu : block m (B \ A) ∪ (block m A \ block k A) = block m B \ block k A := by
    rw [Equator.Plane.block_sdiff]
    have ha := Equator.Plane.block_mono (le_refl m) hA
    have hb := Equator.Plane.block_mono hk (Finset.Subset.refl A)
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.elim (fun h => ⟨h.1,fun hi => h.2 (hb hi)⟩)
      (fun h => ⟨ha h.1,h.2⟩),
      fun h => if hi : i ∈ block m A then .inr ⟨hi,h.2⟩ else .inl ⟨h.1,hi⟩⟩
  exact (regionEntropy_abs_sub _ hd hu).trans
    (Equator.Plane.Tail.price_le (regionEntropy_submodular _) (regionEntropy_empty _) h.region A hk)

theorem decay (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν) (hν : IsFreeBoundaryState β ν) : ExteriorDecay (Equator.Plane.entropy ν) := by
  intro A
  have h := Equator.Plane.Tail.free hν
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := ((Equator.Plane.Tail.small β A).eventually_lt_const
    (show 0 < ε/4 by positivity)).exists
  obtain ⟨u,hu⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp (bit_decay hp hg hν (block k A))) (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop (A ∪ u.image Prod.fst)] with B hB
  have ha : A ⊆ B := Finset.subset_union_left.trans hB
  have hh : |Equator.Plane.entropy ν A + Equator.Plane.entropy ν B - Equator.Plane.entropy ν (B \ A)| ≤ ε/4 + 2 * quota β A k := by
    refine le_of_tendsto ((((h.tendsto A).add (h.tendsto B)).sub
      (h.tendsto (B \ A))).abs) ?_
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (u.sup Prod.snd + 1)]
      with m hm hn
    have hu' : u ⊆ block m B := by
      intro i hi
      exact Equator.Plane.mem_block.mpr ⟨hB (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),
        (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hi)).trans_le hn⟩
    have hr := hu _ hu'
    rw [Real.dist_eq, sub_zero] at hr
    exact abs_le.mpr (by
      have hp := abs_le.mp (fine h ha hm)
      have hq := abs_le.mp (h.increment A hm)
      have ht := abs_le.mp hr.le
      constructor <;> linarith only [hp.1, hp.2, hq.1, hq.2, ht.1, ht.2])
  rw [Real.dist_eq, sub_zero]
  exact hh.trans_lt (by linarith only [hk,hε])

theorem exterior (b : Length.Band) : ExteriorDecay (entropy b) := by
  have hb := Length.in_band b.property
  have hp : IsPureGibbsState b.val (XY.freeState b) := by
    rw [XY.free_eq_plus_of_le hb.1 (hb.2.trans NonGaussian.Threshold.betaChi_le_critical)]
    exact XY.plus_pure hb.1.le
  exact decay hp (XY.freeState_gibbs _) (XY.freeState_free hb.1.le)

theorem half {C d : ℝ} (a : Panels C d) (b : Length.Band) :
    ∃ K ≥ (0:ℝ), Sweep.Step.HalfBound (entropy b) K :=
  Equator.Loop.Radial.half_bound (partition b) (strip b) (exterior b) a.nonneg (a.bound b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim
end
