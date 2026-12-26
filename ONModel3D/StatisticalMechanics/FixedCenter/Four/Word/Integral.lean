module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Insertion

/-! The inserted moment on all profiles and on the local good event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] [Fintype J] (G : Graph N V E)
  (ξ : J → XY.Charge (Table V E)) (b : J → ℝ) (q : XY.Charge (Table V E))

theorem profile_plain (hs : 0 < s) :
    Integrable (weight G s ξ b q) (radial N V E) ∧
    (∫ x, inserted G s ξ b q x ∂G.snap s) = ∫ p, weight G s ξ b q p ∂radial N V E := by
  simpa only [one_mul] using profile_marked G ξ b q hs
    (f := fun _ => 1) measurable_const (fun _ => by norm_num)

theorem inserted_nonneg (hs : 0 < s) (hb : ∀ j, 0 ≤ b j) :
    0 ≤ ∫ x, inserted G s ξ b q x ∂G.snap s := by
  rw [(profile_plain G ξ b q hs).2]
  exact integral_nonneg_of_ae ((Projection.ae_positive N V E).mono fun _ hp =>
    weight_nonneg G hs ξ hb q hp)

theorem measurableSet_good_record (s L : ℝ) (Y : Finset E) :
    MeasurableSet {x | Elevate.Good s L Y (View.record G s x)} :=
  (View.continuous_record G s).measurable (Elevate.measurableSet_good s L Y)

theorem profile_good (hs : 0 < s) (L : ℝ) (Y : Finset E) :
    (∫ x in {x | Elevate.Good s L Y (View.record G s x)}, inserted G s ξ b q x ∂G.snap s) =
      ∫ p in {p | Elevate.Good s L Y p}, weight G s ξ b q p ∂radial N V E := by
  let S := {p : Profile N V E | Elevate.Good s L Y p}
  have hS : MeasurableSet S := Elevate.measurableSet_good s L Y
  let f := S.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hS
  have he (p : Profile N V E) : |f p| ≤ 1 := by
    by_cases h : p ∈ S <;> simp [f, h]
  rw [← integral_indicator (measurableSet_good_record G s L Y),
    ← integral_indicator hS]
  refine Eq.trans ?_ ((profile_marked G ξ b q hs hf he).2.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : Elevate.Good s L Y (View.record G s x) <;> simp [f, S, h]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have e : View.clear G p ∈ S ↔ p ∈ S := Iff.rfl
    by_cases h : p ∈ S
    · simp only [f, Set.indicator_of_mem (e.mpr h), Set.indicator_of_mem h, one_mul]
    · simp only [f, Set.indicator_of_notMem (mt e.mp h), Set.indicator_of_notMem h, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
