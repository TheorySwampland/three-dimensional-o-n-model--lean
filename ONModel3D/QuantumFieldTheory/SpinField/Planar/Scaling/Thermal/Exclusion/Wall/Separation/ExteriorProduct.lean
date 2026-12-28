module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Carrier

/-! A single family of weak magnetic images is chosen in the
ordinary full-space vacuum. The reference and each insertion
can be tested one exterior event at a time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
  {Γ : Type*} {V : ι → Γ → ProbabilityMeasure Spin} {A : Γ → ProbabilityMeasure Ω}

theorem Carries.cells {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    {q : ι → Spin → α} {Y : α → Field 2 → ℝ}
    (hc : Carries h l j g B ρ M x z) (hq : ∀ i, Measurable (q i))
    (hb : ∀ᶠ i in l, DependsOn (q i) (B i))
    (hy : ∀ a, ProjectsField h l j (entry q a) (Y a)) :
    CellLimit h l j g ρ M.toMeasure x q (fun a => Y a ∘ z) := by
  intro a F
  have he (i) : MeasurableSet {σ | q i σ = a} := hq i (measurableSet_singleton a)
  have hv (i) : Valid (entry q a i) :=
    (show Valid (1:Reading) from ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask (he i)
  have hd : ∀ᶠ i in l, DependsOn (entry q a i) (B i) := by
    filter_upwards [hb] with i hi σ τ hs
    simp [entry,Set.indicator,hi hs]
  refine (hc _ hv hd _ (hy a) F).congr fun i => ?_
  simp only [entry,← Set.indicator_mul_right,Pi.one_apply,mul_one,integral_indicator (he i)]

theorem Shared.of_carriers {g : Sheet h (U : Filter ι) j t I}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j (U : Filter ι) atTop) (hz : Measurable z)
    (hc : Carries h (U : Filter ι) j g B ρ M x z)
    (ha : ∀ k, Carries h (U : Filter ι) j g B (fun i => (V i k).toMeasure) (A k) x z) :
    Shared h (U : Filter ι) j g B ρ V M.toMeasure A x := by
  intro α _ _ _ q hq hb
  have hv (a i) : Valid (entry q a i) :=
    (show Valid (1:Reading) from ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask
      (hq i (measurableSet_singleton a))
  have hs (i σ) : ∑ a, entry q a i σ = 1 := by simp [entry,Set.indicator]
  obtain ⟨Y,hy,hp⟩ := project_whole h hν hS hj hv hs
  exact ⟨fun a => Y a ∘ z,⟨fun a => (hy.1 a).comp hz,fun _ _ => hy.2.1 _ _,fun _ => hy.2.2 _⟩,
    hc.cells hq hb hp,fun k => (ha k).cells hq hb hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
