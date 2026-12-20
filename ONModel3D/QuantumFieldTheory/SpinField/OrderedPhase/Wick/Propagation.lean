module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gap
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Order.IntermediateValue

/-! Propagation of local vanishing along a strict gap. The two parameters
are measured from a slightly earlier configuration, so both lie inside
the open interval of analyticity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation Filter
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe_apply)
open scoped Topology

variable {n : ℕ} {w : Normal} {s : Finset (Fin n)} {x : Config 2 n}
  {F : (Fin n → RealTest) → ℝ}

/-- A strict gap gives one separating level for all sufficiently small
test supports. The finite interpolation lemma also covers empty groups. -/
theorem exists_splitAt_of_gap (hx : gap w s x) :
    ∃ a δ : ℝ, 0 < δ ∧ ∀ f : Fin n → RealTest,
      (∀ i y, f i y ≠ 0 → dist y (x i) < δ) → SplitAt w s a f := by
  let L := (Finset.univ \ s).image (w.level ∘ x)
  let H := s.image (w.level ∘ x)
  have hsep : ∀ u ∈ L, ∀ v ∈ H, u < v := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact hx i (Finset.mem_sdiff.mp hi).2 j hj
  obtain ⟨a, ha, hb⟩ := Order.exists_between_finsets L H hsep
  have hnear : ∀ᶠ z in 𝓝 (0 : Point 2), ∀ i,
      (i ∉ s → w.level (x i + z) < a) ∧ (i ∈ s → a < w.level (x i + z)) := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun z => w.level (x i + z)) (𝓝 0) (𝓝 (w.level (x i))) := by
      have hc : Continuous (fun z => w.level (x i + z)) :=
        w.continuous_level.comp (continuous_const.add continuous_id)
      simpa only [add_zero] using hc.tendsto 0
    by_cases hi : i ∈ s
    · have h : a < w.level (x i) := hb _ (Finset.mem_image_of_mem _ hi)
      filter_upwards [ht.eventually (lt_mem_nhds h)] with z hz
      exact ⟨fun h' => (h' hi).elim, fun _ => hz⟩
    · have h : w.level (x i) < a :=
        ha _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩))
      filter_upwards [ht.eventually (gt_mem_nhds h)] with z hz
      exact ⟨fun _ => hz, fun h' => (hi h').elim⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨a,δ,hδ,fun f hf => ?_⟩
  have h (i : Fin n) (y : Point 2) (hy : f i y ≠ 0) :
      (i ∉ s → w.level y < a) ∧ (i ∈ s → a < w.level y) := by
    have hz : dist (y - x i) 0 < δ := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact hf i y hy
    simpa only [add_sub_cancel] using hd hz i
  exact ⟨fun i hi y hy => (h i y hy).1 hi, fun i hi y hy => (h i y hy).2 hi⟩

theorem moveTests_support (w : Normal) (s : Finset (Fin n)) (t : ℝ)
    {f : Fin n → RealTest} {δ : ℝ} (hf : ∀ i y, f i y ≠ 0 → dist y (x i) < δ) :
    ∀ i y, moveTests w s t f i y ≠ 0 → dist y (move w s t x i) < δ := by
  intro i y hy
  by_cases hi : i ∈ s
  · rw [moveTests, ite_eq_left hi, shiftProbe_apply] at hy
    rw [move, ite_eq_left hi, ← dist_sub_eq_dist_add_left]
    exact hf i _ hy
  · rw [moveTests, ite_eq_right hi] at hy
    rw [move, ite_eq_right hi]
    exact hf i _ hy

/-- Vanishing near one positive time propagates to every positive time
measured from the same separated configuration. -/
theorem GapAnalytic.propagate (ha : GapAnalytic F) (hx : gap w s x)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hz : LocalZero F (move w s u x)) :
    LocalZero F (move w s v x) := by
  obtain ⟨ε,hε,hzero⟩ := hz
  obtain ⟨a,δ,hδ,hsep⟩ := exists_splitAt_of_gap hx
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun f hf hs => ?_⟩
  let g := moveTests w s (-v) f
  have hg : ∀ i, HasCompactSupport (⇑(g i)) := moveTests_compact w s (-v) hf
  have hgx : ∀ i y, g i y ≠ 0 → dist y (x i) < min δ (ε / 2) := by
    simpa only [move_move, add_neg_cancel, move_zero] using moveTests_support w s (-v) hs
  have han := ha w s a g hg (hsep g fun i y hy => (lt_min_iff.mp (hgx i y hy)).1)
  have he : (fun t => F (moveTests w s t g)) =ᶠ[𝓝 u] 0 := by
    have ht : ∀ᶠ t in 𝓝 u, ∀ i, dist (move w s t x i) (move w s u x i) < ε / 2 :=
      eventually_all.mpr fun i => Metric.tendsto_nhds.mp
        (((continuous_apply i).comp (continuous_move_time w s x)).tendsto u) _ (half_pos hε)
    filter_upwards [ht] with t hti
    refine hzero _ (moveTests_compact w s t hg) ?_
    intro i y hy
    have hy' := (lt_min_iff.mp (moveTests_support w s t hgx i y hy)).2
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hy' (hti i)).trans_eq (add_halves ε))
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (Set.mem_Ioi.mpr hu) he (Set.mem_Ioi.mpr hv)
  simpa only [g, moveTests_add, add_neg_cancel, moveTests_zero, Pi.zero_apply] using h

theorem GapAnalytic.invariant (ha : GapAnalytic F) : GapInvariant (LocalZero F) := by
  intro w s t x hx hy
  have hg : gap w s (move w s (min 0 t) x) := by
    rcases le_total 0 t with ht | ht
    · rwa [min_eq_left ht, move_zero]
    · rwa [min_eq_right ht]
  have ht := ((continuous_move_time w s x).tendsto (min 0 t)).eventually (gap_near hg)
  have hl : ∀ᶠ r in 𝓝[<] (min 0 t), r < min 0 t := self_mem_nhdsWithin
  obtain ⟨r,hr,hrg⟩ := (hl.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hr₀,hrt⟩ := lt_min_iff.mp hr
  have hu := neg_pos.mpr hr₀
  have hv := sub_pos.mpr hrt
  have h := Iff.intro (ha.propagate hrg hu hv) (ha.propagate hrg hv hu)
  simpa only [move_move, add_neg_cancel, move_zero, add_sub_cancel] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
