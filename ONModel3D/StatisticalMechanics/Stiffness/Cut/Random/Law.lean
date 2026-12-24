module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Key
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Moment
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The law of the random set. The threshold is uniform in the middle third of the
band, and the parameters are independent, conditioned on having no large value.
The weights of the finite sets form a mixture, and a mean over the weights is an
integral over the threshold and the parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset MeasureTheory

variable {J M n : ℕ} {T : ℝ} {x : Site}

/-- No parameter is large compared with its width. -/
def calm (J M : ℕ) (T : ℝ) : Set (Label J M → ℝ) := {ξ | ∀ a, |ξ a| ≤ width a * T}

/-- The joint law of threshold and parameters before normalization. -/
def joint (J M n : ℕ) (T : ℝ) : Measure (ℝ × (Label J M → ℝ)) :=
  (volume.restrict (Set.Ioc ((n:ℝ) / 3) (2 * n / 3))).prod ((noise width).restrict (calm J M T))

/-- The probability of each finite set. -/
def weight (J M n : ℕ) (T : ℝ) (S : Finset Site) : ℝ :=
  ((joint J M n T).real Set.univ)⁻¹ * (joint J M n T).real {p | carve n p.1 p.2 = S}

theorem measurableSet_calm (J M : ℕ) (T : ℝ) : MeasurableSet (calm J M T) := by
  have : calm J M T = ⋂ a, {ξ | |ξ a| ≤ width a * T} := by ext; simp [calm]
  rw [this]
  exact MeasurableSet.iInter fun a =>
    (isClosed_le (continuous_apply a).abs continuous_const).measurableSet

instance instIsFiniteMeasureNoise : IsFiniteMeasure (noise (width (J := J) (M := M))) :=
  have := isProbabilityMeasure_noise (s := width (J := J) (M := M)) width_pos
  inferInstance

instance instIsFiniteMeasureJoint : IsFiniteMeasure (joint J M n T) := by
  unfold joint
  infer_instance

theorem continuous_crest (x : Site) : Continuous fun ξ : Label J M → ℝ => crest ξ x :=
  continuous_const.add (continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a))

/-- The threshold lies in the middle third and the parameters are not large. -/
theorem ae_joint (J M n : ℕ) (T : ℝ) : ∀ᵐ p ∂joint J M n T,
    p.1 ∈ Set.Icc ((n:ℝ) / 3) (2 * n / 3) ∧ p.2 ∈ calm J M T := by
  rw [joint, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_calm J M T))] with p hp
  exact ⟨Set.Ioc_subset_Icc_self hp.1, hp.2⟩

/-- Every reading of the random set is measurable. -/
theorem measurable_carve (f : Finset Site → ℝ) :
    Measurable fun p : ℝ × (Label J M → ℝ) => f (carve n p.1 p.2) := by
  classical
  let g (b : ↥(box M) → Bool) : ℝ :=
    f ((box M).filter fun x => ∃ h : x ∈ box M, b ⟨x, h⟩ = true)
  let c (p : ℝ × (Label J M → ℝ)) (x : ↥(box M)) : Bool := decide (x.val ∈ carve n p.1 p.2)
  have h (p : ℝ × (Label J M → ℝ)) : f (carve n p.1 p.2) = g (c p) := by
    refine congrArg f (Finset.ext fun x => ?_)
    rw [Finset.mem_filter]
    simp only [c, decide_eq_true_eq]
    exact ⟨fun hx => ⟨carve_subset_box hx, carve_subset_box hx, hx⟩, fun hx => hx.2.2⟩
  simp only [h]
  refine (measurable_of_countable g).comp (measurable_pi_iff.mpr fun x => ?_)
  refine measurable_to_bool ?_
  have hs : (fun p => c p x) ⁻¹' {true} = {p : ℝ × (Label J M → ℝ) |
      0 ≤ rim M x.val ∧ ((n:ℤ) ≤ rim M x.val ∨ p.1 ≤ crest p.2 x.val)} := by
    ext p
    simp only [c, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, mem_carve,
      Set.mem_ofPred_eq]
  rw [hs]
  have hm : MeasurableSet {p : ℝ × (Label J M → ℝ) | p.1 ≤ crest p.2 x.val} :=
    (isClosed_le continuous_fst ((continuous_crest x.val).comp continuous_snd)).measurableSet
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).union hm)

theorem abs_reading_le (f : Finset Site → ℝ) (p : ℝ × (Label J M → ℝ)) :
    |f (carve n p.1 p.2)| ≤ ∑ S ∈ (box M).powerset, |f S| :=
  Finset.single_le_sum (f := fun S => |f S|) (fun _ _ => abs_nonneg _)
    (Finset.mem_powerset.mpr carve_subset_box)

/-- A mean over the weights as an integral. -/
theorem sum_weight_mul (J M n : ℕ) (T : ℝ) (f : Finset Site → ℝ) :
    ∑ S ∈ (box M).powerset, weight J M n T S * f S =
      ((joint J M n T).real Set.univ)⁻¹ * ∫ p, f (carve n p.1 p.2) ∂joint J M n T := by
  classical
  have hm (S : Finset Site) : MeasurableSet {p : ℝ × (Label J M → ℝ) | carve n p.1 p.2 = S} := by
    have h := measurable_carve (J := J) (M := M) (n := n) (fun U => if U = S then 1 else 0)
      (measurableSet_singleton 1)
    convert h using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hS : carve n p.1 p.2 = S <;> simp [hS]
  have h (p : ℝ × (Label J M → ℝ)) : f (carve n p.1 p.2) = ∑ S ∈ (box M).powerset,
      {p : ℝ × (Label J M → ℝ) | carve n p.1 p.2 = S}.indicator (fun _ => f S) p := by
    rw [Finset.sum_eq_single (carve n p.1 p.2)]
    · rw [Set.indicator_of_mem (by exact rfl)]
    · exact fun S _ hS => Set.indicator_of_notMem (fun hp => hS (Eq.symm hp)) _
    · exact fun hn => (hn (Finset.mem_powerset.mpr carve_subset_box)).elim
  simp only [h]
  rw [integral_finsetSum _ fun S _ => (integrable_const _).indicator (hm S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_indicator_const _ (hm S), weight, smul_eq_mul, mul_assoc]

section Mass

variable (hn : 0 < n) (hT : 1 / 2 ≤ (noise (width (J := J) (M := M))).real (calm J M T))
include hn hT

theorem mass_joint : (n:ℝ) / 6 ≤ (joint J M n T).real Set.univ := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [joint, ← Set.univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ,
    measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by linarith only [hn'])]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hT (by linarith only [hn']))
  ring

/-- The random set is a mixture with frontier in the middle part of the band. -/
theorem isMixture_weight (hroom : HasRoom J n T) : IsMixture M n (weight J M n T) := by
  have hpos : 0 < (joint J M n T).real Set.univ :=
    lt_of_lt_of_le (by have : (0:ℝ) < n := Nat.cast_pos.mpr hn
                       positivity) (mass_joint hn hT)
  have hex {S : Finset Site} (hS : weight J M n T S ≠ 0) : ∃ (z : ℝ) (ξ : Label J M → ℝ),
      z ∈ Set.Icc ((n:ℝ) / 3) (2 * n / 3) ∧ ξ ∈ calm J M T ∧ carve n z ξ = S := by
    by_contra hc
    refine hS ?_
    have h0 : (joint J M n T).real {p | carve n p.1 p.2 = S} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      refine .inl (measure_eq_zero_iff_ae_notMem.mpr ?_)
      filter_upwards [ae_joint J M n T] with p hp hS
      exact hc ⟨p.1, p.2, hp.1, hp.2, hS⟩
    rw [weight, h0, mul_zero]
  refine ⟨fun S => mul_nonneg (inv_nonneg.mpr hpos.le) measureReal_nonneg, ?_, ?_, ?_⟩
  · have := sum_weight_mul J M n T fun _ => 1
    simp only [mul_one, integral_const, smul_eq_mul] at this
    rw [this, inv_mul_cancel₀ hpos.ne']
  · intro S hS x hx
    obtain ⟨z, ξ, hz, hξ, rfl⟩ := hex hS
    exact rim_of_mem_carve hroom hξ hz hx
  · intro S hS x hx
    obtain ⟨z, ξ, hz, hξ, rfl⟩ := hex hS
    exact mem_carve_of_rim hroom hξ hz hx

end Mass

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
