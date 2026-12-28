module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Combine

/-! Approximation of bounded densities and closure under uniform
approximation against tests on the full angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : I → Annulus t} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}

variable {μ : Measure Spin} {U Z : Reading}

def loaded (μ : Measure Spin) (U : Reading) := μ.withDensity (fun σ => ENNReal.ofReal (U σ))

theorem loaded_finite [IsFiniteMeasure μ] (hu : Valid U) : IsFiniteMeasure (loaded μ U) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (hu.int μ) (.of_forall fun σ => (hu.2 σ).1)]
  exact ENNReal.ofReal_ne_top

theorem loaded_integral (μ : Measure Spin) (hu : Valid U) (Z : Reading) :
    (∫ σ, Z σ ∂loaded μ U) = ∫ σ, U σ * Z σ ∂μ := by
  rw [loaded,integral_withDensity_eq_integral_toReal_smul hu.1.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hu.2 _).1,smul_eq_mul]

theorem test_loss {T : Reading} (hu : Integrable U μ) (hz : Integrable Z μ) (ht : Valid T) :
    |(∫ σ, U σ * T σ ∂μ) - ∫ σ, Z σ * T σ ∂μ| ≤ loss μ U Z := by
  have hb : ∀ᵐ σ ∂μ, ‖T σ‖ ≤ 1 :=
    .of_forall fun σ => (Real.norm_of_nonneg (ht.2 σ).1).trans_le (ht.2 σ).2
  have ha := hu.mul_bdd ht.1.aestronglyMeasurable hb
  have hc := hz.mul_bdd ht.1.aestronglyMeasurable hb
  rw [← integral_sub ha hc]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (ha.sub hc).abs (hu.sub hz).abs fun σ => ?_)
  change |U σ * T σ - Z σ * T σ| ≤ |U σ - Z σ|
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ht.abs σ)

theorem Approximable.density [∀ i, IsFiniteMeasure (ρ i)]
    (hm : Approximable h l j g B ρ X) (hS : IsRawField S) (hx : ∀ i, Valid (X i))
    (hs : Supported h l j D g) (hb : ∀ᶠ i in l, B i ⊆ D i) :
    StepDensity h l j g B D ρ (fun i => loaded (ρ i) (X i)) := by
  intro ε hε
  obtain ⟨m,hm,he⟩ := hm _ hε
  refine ⟨1,one_pos,m,hm,?_⟩
  filter_upwards [he,hm.on_table hs hb] with i hi hd
  have hv := hm.valid hS i
  refine ⟨hv,hd,fun Y hy _ => ?_⟩
  rw [loaded_integral _ (hx i),one_mul]
  exact (test_loss ((hx i).int _) (hv.int _) hy).trans_lt hi

theorem StepDensity.limit (ht : ∀ δ > (0:ℝ), ∃ ζ, StepDensity h l j g B D ρ ζ ∧
    ∀ᶠ i in l, ∀ X : Reading, Valid X → DependsOn X (D i) →
      |(∫ σ, X σ ∂η i) - ∫ σ, X σ ∂ζ i| < δ) :
    StepDensity h l j g B D ρ η := by
  intro ε hε
  obtain ⟨ζ,hζ,he⟩ := ht _ (half_pos hε)
  obtain ⟨C,hc,m,hm,hf⟩ := hζ _ (half_pos hε)
  refine ⟨C,hc,m,hm,?_⟩
  filter_upwards [he,hf] with i hi hi'
  exact ⟨hi'.1,hi'.2.1,fun X hx hd => (abs_sub_le ..).trans_lt
    ((add_lt_add (hi X hx hd) (hi'.2.2 X hx hd)).trans_eq (add_halves ε))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
