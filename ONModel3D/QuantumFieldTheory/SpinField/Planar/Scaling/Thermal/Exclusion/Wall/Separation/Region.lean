module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Localize

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Record

/-! Magnetic measurability on a physical region, modulo the null
sets of the actual field law. No support restriction is made on the
rest of the magnetic record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}
open Recovery.Smooth QFTInfra.Foundation

variable {U : Set (Point 2)} {X : Field 2 → Γ}

def Seen (Q : FieldLaw 2) (U : Set (Point 2)) (X : Field 2 → Γ) : Prop :=
  ∃ Y, Measurable[Exterior.information U] Y ∧ Y =ᵐ[Q.toMeasure] X

def readings (g : I → Annulus t) (ω : Field 2) : I → ℝ := fun k => ω (g k).val

omit [Countable Γ] [MeasurableSingletonClass Γ] in
theorem Seen.comp {Δ : Type*} [MeasurableSpace Δ] (ha : Seen Q U X)
    {f : Γ → Δ} (hf : Measurable f) : Seen Q U (f ∘ X) := by
  obtain ⟨Y,hy,he⟩ := ha
  exact ⟨f ∘ Y,hf.comp hy,he.fun_comp f⟩

omit [Countable Γ] in
theorem Seen.event (ha : Seen Q U X) (k : Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Decision (Exterior.Window U),
      (∫ ω, |{τ | X τ = k}.indicator 1 ω - F.read (Exterior.record U ω)| ∂Q.toMeasure) < ε := by
  obtain ⟨Y,hy,he⟩ := ha
  obtain ⟨E,hm,he'⟩ := hy (measurableSet_singleton k)
  have : IsProbabilityMeasure (Q.toMeasure.map (Exterior.record U)) :=
    (Measure.isProbabilityMeasure_map_iff (Exterior.measurable_record U).aemeasurable).mpr
      inferInstance
  obtain ⟨F,hF⟩ := Decision.event (μ := Q.toMeasure.map (Exterior.record U)) hm hε
  rw [event_distance F hm,
    integral_map (f := fun x => |E.indicator 1 x - F.read x|) (Exterior.measurable_record U).aemeasurable
    (((measurable_const (a := (1:ℝ))).indicator hm).sub F.measurable).abs.aestronglyMeasurable] at hF
  refine ⟨F,lt_of_eq_of_lt (integral_congr_ae ?_) hF⟩
  filter_upwards [he] with ω hω
  have hu : Exterior.record U ω ∈ E ↔ X ω = k := by
    change ω ∈ Exterior.record U ⁻¹' E ↔ _
    rw [he']
    exact iff_of_eq (congrArg (· = k) hω)
  simp only [Set.indicator,Set.mem_ofPred_eq,hu,Pi.one_apply]

omit [Countable Γ] in
theorem chargeCost_eq (hb : Measurable b) (Q : FieldLaw 2) (g : I → Annulus t)
    (k : Γ) (F : Decision I) :
    chargeCost (record g Q) b k F = ∫ ω,
      |{τ | b (readings g τ) = k}.indicator 1 ω - F.read (readings g ω)| ∂Q.toMeasure := by
  have he : MeasurableSet {x | b x = k} := hb (measurableSet_singleton k)
  rw [chargeCost,event_distance F he,record,
    integral_map (f := fun x => |{z | b z = k}.indicator 1 x - F.read x|) (record_measurable g).aemeasurable
    (((measurable_const (a := (1:ℝ))).indicator he).sub F.measurable).abs.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun ω => by simp [Set.indicator]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
