module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Stationary
import Mathlib.Analysis.Normed.Group.Tannery

/-! Infinite-volume factorial moments. A fixed polynomial in the arrow
counts is still summable against the common factorial bound. In particular
the mean count on each bond retains the finite-volume energy formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {B : Type} [Fintype B] {β : ℝ}

theorem summable_falling_weight (A : B → ℝ) (k : B → ℕ) :
    Summable (fun m => falling m k * weight A m) := by
  let f := fun m => falling m k * weight A m
  let g := fun m => m+k
  have hi : Function.Injective g := fun _ _ h => add_right_cancel h
  have hz (m) (h : m ∉ Set.range g) : f m = 0 := by
    have hn : ¬ k ≤ m := fun hle => h ⟨m-k,funext fun i => Nat.sub_add_cancel (hle i)⟩
    rw [show f m = falling m k * weight A m from rfl,falling_zero hn,zero_mul]
  have he : f ∘ g = fun m => ratePower A k * weight A m := funext fun _ => lower_weight _ _ _
  have hs := (summable_weight A).hasSum.mul_left (ratePower A k)
  rw [← he] at hs
  exact ((hi.hasSum_iff hz).mp hs).summable

theorem integral_sample_of_summable (μ : ProbabilityMeasure Counts) (j : B ↪ LatticeArrow)
    {F : (B → ℕ) → ℝ} (hf : ∀ k, 0 ≤ F k)
    (hs : Summable (fun k => F k * μ.toMeasure.real (observation j k))) :
    Integrable (fun m => F (sample j m)) μ.toMeasure ∧
      (∫ m, F (sample j m) ∂μ.toMeasure) = ∑' k, F k * μ.toMeasure.real (observation j k) := by
  have hp (k) : μ.toMeasure.map (sample j) {k} =
      ENNReal.ofReal (μ.toMeasure.real (observation j k)) := by
    rw [ofReal_measureReal,Measure.map_apply (measurable_sample j) (measurableSet_singleton k)]
    rfl
  have hm := (measurable_of_countable F).aestronglyMeasurable (μ := μ.toMeasure.map (sample j))
  have h := integral_of_weighted_sum hp (fun _ => measureReal_nonneg) hf hs.hasSum
  rw [integrable_map_measure hm (measurable_sample j).aemeasurable,
    integral_map (measurable_sample j).aemeasurable hm] at h
  exact h

theorem limitLaw_integral (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    {F : (B → ℕ) → ℝ} (hf : ∀ k, 0 ≤ F k)
    (hs : Summable (fun k => F k * weight (fun _ => β/2) k)) :
    Integrable (fun m => F (sample j m)) (limitLaw c hβ).toMeasure ∧
      (∫ m, F (sample j m) ∂(limitLaw c hβ).toMeasure) = ∑' k, F k * localMass c β j k := by
  have h := integral_sample_of_summable (limitLaw c hβ) j hf
  simp only [limitLaw_probability] at h
  exact h (Summable.of_nonneg_of_le (fun k => mul_nonneg (hf k) (localMass_nonneg c hβ j k))
    (fun k => mul_le_mul_of_nonneg_left (localMass_le c hβ j k) (hf k)) hs)

theorem tendsto_sample_integral (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    {F : (B → ℕ) → ℝ} (hf : ∀ k, 0 ≤ F k)
    (hs : Summable (fun k => F k * weight (fun _ => β/2) k))
    {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ m, F (sample j m) ∂(volume c hβ (Ω i)).toMeasure) l
      (𝓝 (∫ m, F (sample j m) ∂(limitLaw c hβ).toMeasure)) := by
  let f := fun i k => F k * (volume c hβ (Ω i)).toMeasure.real (observation j k)
  have hn (i k) : 0 ≤ f i k := mul_nonneg (hf k) measureReal_nonneg
  have hb (i) (hi : sites j ⊆ Ω i) (k) :
      f i k ≤ F k * weight (fun _ => β/2) k :=
    mul_le_mul_of_nonneg_left (volume_probability_le c hβ j hi k) (hf k)
  rw [(limitLaw_integral c hβ j hf hs).2]
  have ht := tendsto_tsum_of_dominated_convergence (f := f) hs
    (fun k => (tendsto_probability c hβ j k hΩ).const_mul (F k))
    ((hΩ (sites j)).mono fun i hi k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn i k)]
      exact hb i hi k)
  apply ht.congr'
  filter_upwards [hΩ (sites j)] with i hi
  exact (integral_sample_of_summable _ j hf
    (Summable.of_nonneg_of_le (hn i) (hb i hi) hs)).2.symm

theorem limitLaw_falling (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    Integrable (fun m => falling (sample j m) k) (limitLaw c hβ).toMeasure ∧
      (∫ m, falling (sample j m) k ∂(limitLaw c hβ).toMeasure) =
        ratePower (fun _ => β/2) k * (moment (spinState c β) (word j k)).re := by
  have hs := summable_falling_weight (fun _ => β/2) k
  have hf := fun m => falling_nonneg m k
  refine ⟨(limitLaw_integral c hβ j hf hs).1,?_⟩
  exact tendsto_nhds_unique
    (tendsto_sample_integral c hβ j hf hs (Ω := id) (fun S => eventually_ge_atTop S))
    (tendsto_falling c hβ j k (fun S => eventually_ge_atTop S))

def oneArrow (a : LatticeArrow) : Unit ↪ LatticeArrow := ⟨fun _ => a,fun _ _ _ => rfl⟩

theorem moment_oneArrow (μ : ProbabilityMeasure (SpinConfiguration 2)) (a : LatticeArrow) :
    (moment μ (word (oneArrow a) 1)).re = readings μ (bondValue 2 a.1) := by
  let p := word (oneArrow a) 1
  have hi := (continuous_character p).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  refine (integral_re hi).symm.trans ?_
  rw [readings]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [p,character_word,Fintype.prod_unique,Pi.one_apply,pow_one,bondValue_apply,inner_eq]
  change re (arrowValue a σ) = _
  unfold arrowValue
  split
  · rfl
  · rw [re,Circle.coe_inv_eq_conj,Complex.conj_re]
    rfl

theorem limitLaw_arrow (c : Colour) (hβ : 0 ≤ β) (a : LatticeArrow) :
    Integrable (fun m => (m a : ℝ)) (limitLaw c hβ).toMeasure ∧
      (∫ m, (m a : ℝ) ∂(limitLaw c hβ).toMeasure) =
        β/2 * readings (spinState c β) (bondValue 2 a.1) := by
  have h := limitLaw_falling c hβ (oneArrow a) (Pi.single () 1)
  have he : Pi.single () (1 : ℕ) = (1 : Unit → ℕ) := by ext i; cases i; simp
  simp only [falling_single,ratePower_single] at h
  rw [he,moment_oneArrow] at h
  exact h

theorem limitLaw_count (c : Colour) (hβ : 0 ≤ β) (e : LatticeBond) :
    Integrable (fun m => (count m e : ℝ)) (limitLaw c hβ).toMeasure ∧
      (∫ m, (count m e : ℝ) ∂(limitLaw c hβ).toMeasure) =
        β * readings (spinState c β) (bondValue 2 e) := by
  obtain ⟨hi,hp⟩ := limitLaw_arrow c hβ (e,true)
  obtain ⟨hj,hm⟩ := limitLaw_arrow c hβ (e,false)
  simp only [count,Nat.cast_add]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,hp,hm,← add_mul,add_halves]

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
