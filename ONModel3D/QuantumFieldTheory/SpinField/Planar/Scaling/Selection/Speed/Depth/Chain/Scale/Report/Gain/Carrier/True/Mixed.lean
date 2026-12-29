module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Deviation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two sets of blocks can be removed from a region one after the other
or together. The mixed difference of the logarithmic integrals adds
over the blocks of the first set. Truncated at one it is exponentially
small in the mean when the two sets are far apart. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ} {P : Sensor A c L} {y : Word A N}

/-- The logarithm of the Gibbs integral of the letter weights. -/
@[expose] def free (P : Sensor A c L) (y : Word A N) (T : Finset Site) (σ : Ω) : ℝ :=
  Real.log (part P y T σ)

/-- The mixed difference in two sets of blocks. -/
@[expose] def mixedFree (P : Sensor A c L) (y : Word A N) (T K J : Finset Site) (σ : Ω) : ℝ :=
  free P y T σ - free P y (T \ K) σ - free P y (T \ J) σ + free P y (T \ (K ∪ J)) σ

theorem mixedFree_empty (P : Sensor A c L) (y : Word A N) (T J : Finset Site) (σ : Ω) :
    mixedFree P y T ∅ J σ = 0 := by
  rw [mixedFree,Finset.sdiff_empty,Finset.empty_union]
  ring

theorem mixedFree_insert (P : Sensor A c L) (y : Word A N) (T J S : Finset Site) (v : Site) (σ : Ω) :
    mixedFree P y T (insert v S) J σ = mixedFree P y T S J σ + mixedFree P y (T \ S) {v} J σ := by
  have h₁ : T \ insert v S = (T \ S) \ {v} := by
    ext u
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have h₂ : T \ (insert v S ∪ J) = (T \ S) \ ({v} ∪ J) := by
    ext u
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
    tauto
  have h₃ : T \ (S ∪ J) = (T \ S) \ J := by
    ext u
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  unfold mixedFree
  rw [h₁,h₂,h₃]
  ring

theorem mixedFree_single (P : Sensor A c L) (y : Word A N) (T J : Finset Site) (v : Site) (σ : Ω) :
    mixedFree P y T {v} J σ = -Real.log (ratio P y T J v σ) := by
  have h (S : Finset Site) := (part_pos P y S σ).ne'
  have h₁ : T \ {v} = T.erase v := Finset.sdiff_singleton_eq_erase v T
  have h₂ : T \ ({v} ∪ J) = (T \ J).erase v := by
    ext u
    simp only [Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_union,Finset.mem_erase]
    tauto
  unfold mixedFree free ratio
  rw [h₁,h₂,Real.log_div (mul_ne_zero (h _) (h _)) (mul_ne_zero (h _) (h _)),
    Real.log_mul (h _) (h _),Real.log_mul (h _) (h _)]
  ring

theorem measurable_mixedFree (P : Sensor A c L) (y : Word A N) (T K J : Finset Site) :
    Measurable (mixedFree P y T K J) :=
  (((measurable_part P y _).log.sub (measurable_part P y _).log).sub
    (measurable_part P y _).log).add (measurable_part P y _).log

private theorem log_near {q : ℝ} (hq : 0 < q) : min 1 |Real.log q| ≤ 2 * |q-1| := by
  by_cases h : 1/2 ≤ q
  · refine (min_le_right _ _).trans ?_
    rcases le_total 1 q with h₁ | h₁
    · rw [abs_of_nonneg (Real.log_nonneg h₁),abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [Real.log_le_sub_one_of_pos hq,h₁]
    · rw [abs_of_nonpos (Real.log_nonpos hq.le h₁),abs_of_nonpos (sub_nonpos.mpr h₁)]
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
      rw [Real.log_inv] at hl
      have hi : q⁻¹ - 1 ≤ 2 * (1-q) := by
        have he : q⁻¹ - 1 = q⁻¹ * (1-q) := by rw [mul_sub,inv_mul_cancel₀ hq.ne',mul_one]
        rw [he]
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h₁)
        rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) h
      linarith only [hl,hi]
  · refine (min_le_left _ _).trans ?_
    rw [abs_of_nonpos (by linarith only [h])]
    linarith only [h]

private theorem min_add (a b : ℝ) : min 1 |a+b| ≤ min 1 |a| + min 1 |b| := by
  have ha : 0 ≤ min 1 |a| := le_min zero_le_one (abs_nonneg _)
  have hb : 0 ≤ min 1 |b| := le_min zero_le_one (abs_nonneg _)
  rcases le_total 1 |a| with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hb)
  rcases le_total 1 |b| with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left ha)
  rw [min_eq_right h,min_eq_right h']
  exact (min_le_right _ _).trans (abs_add_le a b)

variable {ν : ProbabilityMeasure Ω}

/-- Blocks K at distance at least n-4 from the blocks J in the region T. -/
theorem mixed_mean (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L N : ℕ} {P : Sensor A o L} {ρ : Measure (Word A N)} [IsProbabilityMeasure ρ]
      {κ : ℝ}, 0 < κ → Floor P κ → P.Records ν ρ → ∀ {n : ℕ}, 16 ≤ n → ∀ T K J : Finset Site,
      K ⊆ T → (∀ v ∈ K, P.Small N (move v (domain n)) δ) →
      (∀ v ∈ K, ∀ u ∈ J, u ∉ move v (domain n)) →
      (∫ p, min 1 |mixedFree P p.1 T K J p.2| ∂ρ ⊗ₘ P.posterior ν N) ≤
        K.card * (C * (1+(n:ℝ))^2 * Real.exp (-(c*n))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := ratio_mean hν ht
  refine ⟨δ,2*C,c,hδ,mul_pos two_pos hC,hc,?_⟩
  intro A _ _ _ o L N P ρ _ κ hκ hP hr n hn T K J hK hs hJ
  let μ := ρ ⊗ₘ P.posterior ν N
  have hi (S W : Finset Site) : Integrable (fun p : Word A N × Ω =>
      min 1 |mixedFree P p.1 S W J p.2|) μ := by
    have hm : Measurable fun p : Word A N × Ω => min 1 |mixedFree P p.1 S W J p.2| :=
      measurable_from_prod_countable_right fun y =>
        measurable_const.min (measurable_mixedFree P y S W J).abs
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p => ?_)
    · rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _
  induction K using Finset.induction_on with
  | empty =>
    simp only [mixedFree_empty,abs_zero,min_eq_right zero_le_one,integral_zero,Finset.card_empty,
      Nat.cast_zero,zero_mul,le_refl]
  | insert v S hv ih =>
    have hS := ih ((Finset.subset_insert v S).trans hK)
      (fun u hu => hs u (Finset.mem_insert_of_mem hu)) fun u hu => hJ u (Finset.mem_insert_of_mem hu)
    have hvT : v ∈ T \ S := Finset.mem_sdiff.mpr ⟨hK (Finset.mem_insert_self v S),hv⟩
    have hv' := h hκ hP hr hn (hs v (Finset.mem_insert_self v S)) (T \ S) J hvT
      (hJ v (Finset.mem_insert_self v S))
    have h₁ : (∫ p, min 1 |mixedFree P p.1 (T \ S) {v} J p.2| ∂μ) ≤
        2 * ∫ p, |ratio P p.1 (T \ S) J v p.2 - 1| ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hi _ _) ?_ fun p => ?_
      · refine Integrable.const_mul ?_ 2
        have hb (y : Word A N) := ratio_bounded hκ hP y (T \ S) J v
        choose B hB using fun y => (hb y).2
        have hm : Measurable fun p : Word A N × Ω => |ratio P p.1 (T \ S) J v p.2 - 1| :=
          measurable_from_prod_countable_right fun y => ((hb y).1.sub measurable_const).abs
        refine Integrable.of_bound hm.aestronglyMeasurable (∑ y, |B y| + 1) (.of_forall fun p => ?_)
        rw [Real.norm_eq_abs,abs_abs]
        refine (abs_sub _ _).trans (add_le_add ((hB p.1 p.2).trans ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun y => |B y|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ p.1)))) (by norm_num))
      · dsimp only
        rw [mixedFree_single,abs_neg]
        exact log_near (ratio_pos ..)
    have h₂ : (∫ p, min 1 |mixedFree P p.1 T (insert v S) J p.2| ∂μ) ≤
        (∫ p, min 1 |mixedFree P p.1 T S J p.2| ∂μ) +
          ∫ p, min 1 |mixedFree P p.1 (T \ S) {v} J p.2| ∂μ := by
      rw [← integral_add (hi _ _) (hi _ _)]
      refine integral_mono (hi _ _) ((hi _ _).add (hi _ _)) fun p => ?_
      dsimp only
      rw [mixedFree_insert]
      exact min_add _ _
    rw [Finset.card_insert_of_notMem hv]
    push_cast
    change (∫ p, min 1 |mixedFree P p.1 T (insert v S) J p.2| ∂μ) ≤ _
    refine h₂.trans ((add_le_add hS (h₁.trans (mul_le_mul_of_nonneg_left hv' zero_le_two))).trans_eq ?_)
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
