module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Continuum

/-!
# Absolute mass of the two-spectator contact region

Choose the sign separately at each configuration. This turns the
signed estimate with a measurable cutoff into a total variation bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice

theorem integrable_magneticSplit (hMom : RepresentsCompactMoments μ K) (hk : Conformal K Δ)
    (B : ℝ) (t : Spacing) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    Integrable (fun Y : Config 2 (n+1) =>
      magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Y 0, Fin.tail Y)) := by
  let m := fun _ : Config 2 (n+1) => (1 : ℝ)
  have he (Y : Config 2 (n+1)) :=
    magneticSplitDensity_eq_sum K Δ B t f hA m (Y 0, Fin.tail Y)
  simp only [m, one_mul, Fin.cons_self_tail] at he
  simp_rw [he]
  refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun b _ => ?_
  apply Integrable.const_mul
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun s _ => ?_
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun i _ =>
    integrable_splitTerm t hMom hk hf hA continuous_const l b j s i

/-- Absorb the pointwise sign into a cutoff without enlarging its support. -/
theorem absolute_cut {m g : Config 2 (n+1) → ℝ} (hm : AEStronglyMeasurable m volume)
    (hg : Integrable g) (hb : ∀ Y, |m Y| ≤ 1) :
    ∃ w : Config 2 (n+1) → ℝ, AEStronglyMeasurable w volume ∧ (∀ Y, |w Y| ≤ 1) ∧
      (∀ Y, w Y ≠ 0 → m Y ≠ 0) ∧ ∀ Y, w Y * g Y = |m Y * g Y| := by
  refine ⟨fun Y => |m Y * g Y| / g Y, ?_, ?_, ?_, ?_⟩
  · exact ((hm.aemeasurable.mul hg.aemeasurable).abs.div hg.aemeasurable).aestronglyMeasurable
  · intro Y
    rw [abs_div, abs_abs, abs_mul, mul_div_assoc]
    exact (mul_le_of_le_one_right (abs_nonneg _) (div_self_le_one _)).trans (hb Y)
  · intro Y hne hz
    exact hne (by simp [hz])
  · intro Y
    by_cases hz : g Y = 0
    · simp [hz]
    exact div_mul_cancel₀ _ hz

theorem measurableSet_nearPair (n : ℕ) (r : ℝ) :
    MeasurableSet {Y : Config 2 (n+1) | NearPair r Y} := by
  have hm (i : Fin n) : MeasurableSet {Y : Config 2 (n+1) | ‖Y i.succ - Y 0‖ ≤ r} :=
    measurableSet_le ((measurable_pi_apply i.succ).sub (measurable_pi_apply 0)).norm
      measurable_const
  have he : {Y : Config 2 (n+1) | NearPair r Y} =
      ⋃ ij : PairIndex n, pairRegion Set.univ r ij := by
    ext Y
    rw [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i,j,hij,hi,hj⟩
      exact ⟨⟨(i,j),hij⟩, Set.mem_univ _, hi, hj⟩
    · rintro ⟨⟨⟨i,j⟩,hij⟩,_,hi,hj⟩
      exact ⟨i,j,hij,hi,hj⟩
  rw [he]
  exact MeasurableSet.iUnion fun ij =>
    MeasurableSet.univ.inter ((hm ij.val.1).inter (hm ij.val.2))

end Slice

open Slice

/-- Absolute mass on a possibly discontinuous double-contact cutoff. -/
theorem magneticSplit_abs_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), 0 < u →
      ∀ m : Config 2 (n+1) → ℝ, AEStronglyMeasurable m volume → (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → NearPair (d*u) Y) →
        (∫ q : Point 2 × Config 2 n, |m (Fin.cons q.1 q.2) *
          magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q|) ≤
            C * (t.val ^ (2*Δ - 3 - p) * u ^ (6 - 2*p)) := by
  obtain ⟨C,hC,hb⟩ := magneticSplit_near_bound hν hS h hp hp' B hf hA hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t ht u hu m hm hm' hn
  obtain ⟨w,hw,hw',hs,he⟩ := absolute_cut hm
    (integrable_magneticSplit h.moments h.primary B t hf hA) hm'
  refine le_trans ?_ ((le_abs_self _).trans
    (ht u hu w hw hw' fun Y hY => hn Y (hs Y hY)))
  apply le_of_eq
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simpa only [Fin.cons_zero, Fin.tail_cons] using (he (Fin.cons q.1 q.2)).symm

/-- The whole double-contact region, with no cancellation at all. -/
theorem magneticSplit_set_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), 0 < u →
      (∫ q in {q : Point 2 × Config 2 n | NearPair (d*u) (Fin.cons q.1 q.2)},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q|) ≤
          C * (t.val ^ (2*Δ - 3 - p) * u ^ (6 - 2*p)) := by
  classical
  obtain ⟨C,hC,hb⟩ := magneticSplit_abs_near hν hS h hp hp' B hf hA hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t ht u hu
  let E := {Y : Config 2 (n+1) | NearPair (d*u) Y}
  let m := E.indicator fun _ => (1 : ℝ)
  have hE := measurableSet_nearPair n (d*u)
  have hm : AEStronglyMeasurable m volume := aestronglyMeasurable_const.indicator hE
  have hm' (Y) : |m Y| ≤ 1 := by
    by_cases hY : Y ∈ E <;> simp [m,hY]
  have hs (Y) (hY : m Y ≠ 0) : NearPair (d*u) Y := by
    by_contra hn
    exact hY (Set.indicator_of_notMem (show Y ∉ E from hn) _)
  have hc : Measurable (fun q : Point 2 × Config 2 n => (Fin.cons q.1 q.2 : Config 2 (n+1))) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply j).comp measurable_snd
  have hE' : MeasurableSet {q : Point 2 × Config 2 n | NearPair (d*u) (Fin.cons q.1 q.2)} :=
    hE.preimage hc
  rw [← integral_indicator hE']
  refine le_trans (le_of_eq ?_) (ht u hu m hm hm' hs)
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  by_cases hq : Fin.cons q.1 q.2 ∈ E
  · simp [m, E, show NearPair (d*u) (Fin.cons q.1 q.2) from hq]
  · simp [m, E, show ¬ NearPair (d*u) (Fin.cons q.1 q.2) from hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
