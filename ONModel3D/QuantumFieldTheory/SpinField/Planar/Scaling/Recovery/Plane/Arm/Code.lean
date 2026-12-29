module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code.Generate
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Events and bounded readings of the subrecord are functions of its binary code. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Record

open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
  {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {c : Ω → Product.Code}

theorem Generates.bounded (h : @Generates Ω mΩ μ m c) (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : Measurable[m] f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    ∃ F : Product.Code → ℝ, Measurable F ∧ (∀ w, |F w| ≤ C) ∧ f =ᵐ[μ] F ∘ c := by
  have hp : MemLp f 2 μ := MemLp.of_bound (hf.mono hm le_rfl).aestronglyMeasurable C
    (hb.mono fun ω hω => (Real.norm_eq_abs _).trans_le hω)
  have hx : hp.toLp f ∈ @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hf.stronglyMeasurable.aestronglyMeasurable.congr hp.coeFn_toLp.symm)
  obtain ⟨g,hg,heg⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp (h hx)
  obtain ⟨u,hu,he⟩ := hg.measurable.exists_eq_measurable_comp (f := c)
  let F (w : Product.Code) := max (-C) (min C (u w))
  have hF : Measurable F := measurable_const.max (measurable_const.min hu)
  refine ⟨F,hF,fun w => abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hC) (min_le_left _ _)⟩,?_⟩
  filter_upwards [hp.coeFn_toLp.symm.trans heg,hb] with ω hω hb
  have hval : f ω = u (c ω) := hω.trans (congrFun he ω)
  change f ω = max (-C) (min C (u (c ω)))
  rw [← hval,min_eq_right (abs_le.mp hb).2,max_eq_right (abs_le.mp hb).1]

theorem Generates.event (h : @Generates Ω mΩ μ m c) (hm : m ≤ mΩ) {s : Set Ω}
    (hs : MeasurableSet[m] s) : ∃ t : Set Product.Code, MeasurableSet t ∧ s =ᵐ[μ] c ⁻¹' t := by
  classical
  have hb : ∀ᵐ ω ∂μ, |s.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 :=
    Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ s <;> simp [hω]
  obtain ⟨g,hg,_,he⟩ := h.bounded (mΩ := mΩ) hm (measurable_const.indicator hs) zero_le_one hb
  refine ⟨{w | g w = 1},measurableSet_eq_fun hg measurable_const,?_⟩
  filter_upwards [he] with ω hω
  change (ω ∈ s) ↔ (g (c ω) = 1)
  change s.indicator (fun _ => (1 : ℝ)) ω = g (c ω) at hω
  rw [← hω]
  by_cases hω' : ω ∈ s <;> simp [hω']

theorem exists_code (μ : @Measure Ω mΩ) [IsFiniteMeasure μ] [@MeasurableSpace.CountablyGenerated Ω mΩ]
    (hm : m ≤ mΩ) :
    ∃ c : Ω → Product.Code, Measurable[m] c ∧
      ∀ s : Set Ω, MeasurableSet[m] s → ∃ t : Set Product.Code, MeasurableSet t ∧ s =ᵐ[μ] c ⁻¹' t := by
  obtain ⟨c,hc,hg⟩ := exists_generator (mΩ := mΩ) μ hm
  exact ⟨c,hc,fun _ hs => hg.event (mΩ := mΩ) hm hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Record
end
