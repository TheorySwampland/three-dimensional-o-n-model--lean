module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Surface

/-! Restrict the magnetic table of a selected angular charge to
the local observations used in comparing one translated sector. -/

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
open QFTInfra.Foundation Recovery.Smooth
open Recovery (location)

def takeRecord (g : I → Annulus t) (x : Annulus t → ℝ) := x ∘ g

theorem takeRecord_measurable (g : I → Annulus t) : Measurable (takeRecord g) :=
  Measurable.of_eval fun k => measurable_pi_apply (g k)

omit [Countable Γ] in
private theorem local_integral (Q : FieldLaw 2) (g : I → Annulus t) (hb : Measurable b)
    (F : Decision I) (k : Γ) :
    (∫ x in {x | b x = k}, F.read x ∂record g Q) =
      ∫ ω, {x | b x = k}.indicator F.read (readings g ω) ∂Q.toMeasure := by
  have he : MeasurableSet {x | b x = k} := hb (measurableSet_singleton k)
  rw [← integral_indicator he,record,integral_map (record_measurable g).aemeasurable
    (F.measurable.indicator he).aestronglyMeasurable]
  rfl

omit [Countable Γ] in
theorem Table.subrecord (g : I → Annulus t) (hb : Measurable b)
    (ht : Table h l j id L (b ∘ takeRecord g)) :
    Table h l j g L b := by
  refine ⟨ht.observed,hb,fun k F => ?_⟩
  have hu := ht.mixed k (F.pull g)
  rw [local_integral Q id ht.measurable] at hu
  rw [local_integral Q g hb]
  have he (ω : Field 2) : takeRecord g (readings id ω) = readings g ω := rfl
  have hv (ω : Field 2) : (F.pull g).read (readings id ω) = F.read (readings g ω) := rfl
  simp only [Set.indicator,Set.mem_ofPred_eq,Function.comp_apply,he,hv] at hu ⊢
  exact hu

variable {U : Set (Point 2)}

def windows (hu : ∀ x ∈ U, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t) : Exterior.Window U → Annulus t :=
  fun f => ⟨f.val,fun x hx => hu x (Classical.byContradiction fun he => hx (f.property x he))⟩

theorem windows_supported (hS : IsRawField S) (hu : ∀ x ∈ U, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hs : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ D i) :
    Supported h l j D (windows hu) := by
  intro k
  filter_upwards [hs] with i hi
  exact (Exterior.local_lattice hS (probeUnit ν S p) (Window.mesh h (j i))
    (Exterior.evaluate k.property)).mono hi

omit [Countable Γ] [MeasurableSingletonClass Γ] in
theorem windows_nearby (hu : ∀ x ∈ U, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hs : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ D i)
    {f : (Exterior.Window U → ℝ) → Γ} (hf : Measurable f) :
    Nearby h l j t D (f ∘ Exterior.record U) :=
  ⟨U,⟨_,hf.comp (comap_measurable _),Filter.EventuallyEq.rfl⟩,hu,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
