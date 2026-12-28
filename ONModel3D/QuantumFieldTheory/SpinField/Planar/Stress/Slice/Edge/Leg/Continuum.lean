module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Mask

/-!
# The continuum word on the full single-contact region

At the precise magnetic dimension a ball on the scale of the physical
half-width has bounded absolute mass. The integer resolution does not
enter the continuum estimate.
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

open Slice

/-- The exact power in the Wick comparison compensates the stress
normalization. The mask may depend on all the coordinates. -/
theorem magneticSplit_leg_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u →
      ∀ m : Config 2 (n+1) → ℝ, AEStronglyMeasurable m volume → (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → NearLeg (d*u) Y) →
        |∫ q : Point 2 × Config 2 n, m (Fin.cons q.1 q.2) *
          magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q| ≤ C * (u / t.val)^3 := by
  obtain ⟨L,U,hL,hU,hw⟩ := testWeight_window hf hA
  have hp : 0 < 2*Δ := by linarith [h.lower]
  have hp' : 2*Δ < 3 := by linarith [h.upper]
  obtain ⟨C,_,hc⟩ := Leg.masked_cost hp hp' hL hd
    (mul_nonneg hU (Leg.count_pos (n+2) zero_le_one).le)
  obtain ⟨D,hD,hs⟩ := Leg.cubic_sum Δ B C hp' n
  refine ⟨D,hD,?_⟩
  intro t ht u hu m hm hb hn
  have hterm (l b j s i) : Integrable (splitTerm K t f A m l b j s i) ∧
      |t.val ^ (2*Δ) * ∫ Y, splitTerm K t f A m l b j s i Y| ≤ C * u ^ 3 := by
    apply hc t ht u hu j s
    · have hi := integrable_splitTerm (m := fun _ => 1) t h.moments h.primary hf hA
        continuous_const l b j s i
      have he : splitTerm K t f A m l b j s i =
          m * splitTerm K t f A (fun _ => 1) l b j s i := by
        ext Y
        simp only [Pi.mul_apply, splitTerm, testWeight, one_mul, mul_assoc]
      rw [he]
      exact hm.mul hi.aestronglyMeasurable
    · let v := (Real.sqrt 2 * t.val) • faceDirection j s
      have hv : v ≠ 0 := smul_ne_zero (mul_ne_zero (by positivity) t.property.ne')
        (faceDirection_ne_zero j s)
      filter_upwards [Leg.kernel_bound hν hS h v hv (Fin.cons i (Fin.cons i l))] with Y hY hne
      obtain ⟨hZ, hw', hm'⟩ := hw m l b Y (hb Y) (ne_zero_and_ne_zero_of_mul hne).1
      obtain ⟨k,hk⟩ := hn Y hm'
      have hr : d*u ≤ (d+2)*u := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by norm_num)) (t.property.trans_le hu).le
      refine ⟨⟨k,hZ,hk.trans hr⟩,?_⟩
      unfold splitTerm
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hw' hY (abs_nonneg _) hU
  have he : t.val ^ (2*Δ - 3 - 2*Δ) * u^3 = (u / t.val)^3 := by
    rw [show 2*Δ - 3 - 2*Δ = -(3:ℝ) by ring, Real.rpow_neg t.property.le,
      show t.val ^ (3:ℝ) = t.val ^ (3:ℕ) by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast t.val 3,
      div_pow, div_eq_mul_inv, mul_comm]
  rw [splitIntegral_eq_sum_of_integrable B t hA (fun l b j s i => (hterm l b j s i).1), ← he]
  apply hs t u (t.property.trans_le hu).le
  exact fun l b j s i => (hterm l b j s i).2

theorem magneticSplit_abs_leg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u →
      ∀ m : Config 2 (n+1) → ℝ, AEStronglyMeasurable m volume → (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → NearLeg (d*u) Y) →
        (∫ q : Point 2 × Config 2 n, |m (Fin.cons q.1 q.2) *
          magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q|) ≤ C * (u / t.val)^3 := by
  obtain ⟨C,hC,hb⟩ := magneticSplit_leg_bound hν hS h B hf hA hd
  refine ⟨C,hC,?_⟩
  intro t ht u hu m hm hm' hn
  obtain ⟨w,hw,hw',hs,he⟩ := absolute_cut hm
    (integrable_magneticSplit h.moments h.primary B t hf hA) hm'
  refine le_trans ?_ ((le_abs_self _).trans
    (hb t ht u hu w hw hw' fun Y hY => hn Y (hs Y hY)))
  apply le_of_eq
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simpa only [Fin.cons_zero, Fin.tail_cons] using (he (Fin.cons q.1 q.2)).symm

theorem Slice.measurableSet_nearLeg (n : ℕ) (r : ℝ) :
    MeasurableSet {Y : Config 2 (n+1) | NearLeg r Y} := by
  have he : {Y : Config 2 (n+1) | NearLeg r Y} =
      ⋃ k : Fin n, {Y | ‖Y k.succ - Y 0‖ ≤ r} := by
    ext Y
    simp [NearLeg]
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_le ((measurable_pi_apply k.succ).sub (measurable_pi_apply 0)).norm
      measurable_const

/-- A uniform absolute bound on a full ball about any spectator.
In particular the ratio of radii can equal one. -/
theorem magneticSplit_set_leg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u →
      (∫ q in {q : Point 2 × Config 2 n | NearLeg (d*u) (Fin.cons q.1 q.2)},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q|) ≤ C * (u / t.val)^3 := by
  classical
  obtain ⟨C,hC,hb⟩ := magneticSplit_abs_leg hν hS h B hf hA hd
  refine ⟨C,hC,?_⟩
  intro t ht u hu
  let E := {Y : Config 2 (n+1) | NearLeg (d*u) Y}
  let m := E.indicator fun _ => (1 : ℝ)
  have hE := measurableSet_nearLeg n (d*u)
  have hm : AEStronglyMeasurable m volume := aestronglyMeasurable_const.indicator hE
  have hm' (Y) : |m Y| ≤ 1 := by
    by_cases hY : Y ∈ E <;> simp [m,hY]
  have hs (Y) (hY : m Y ≠ 0) : NearLeg (d*u) Y := by
    by_contra hn
    exact hY (Set.indicator_of_notMem (show Y ∉ E from hn) _)
  have hc : Measurable (fun q : Point 2 × Config 2 n => (Fin.cons q.1 q.2 : Config 2 (n+1))) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply j).comp measurable_snd
  have hE' : MeasurableSet {q : Point 2 × Config 2 n | NearLeg (d*u) (Fin.cons q.1 q.2)} :=
    hE.preimage hc
  rw [← integral_indicator hE']
  refine le_trans (le_of_eq ?_) (hb t ht u hu m hm hm' hs)
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  by_cases hq : Fin.cons q.1 q.2 ∈ E
  · simp [m, E, show NearLeg (d*u) (Fin.cons q.1 q.2) from hq]
  · simp [m, E, show ¬ NearLeg (d*u) (Fin.cons q.1 q.2) from hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
