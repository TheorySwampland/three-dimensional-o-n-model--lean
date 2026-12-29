module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! A global field multiplier commutes with each conformal test
and acts on both sides of radial reflection by the same readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical NonGaussian QFTInfra.Foundation Scaling
open Stress (ConformalLaw SameLaw)
open Stress.Multiple.Expansion.Window (kelvin)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

private theorem same_map {n : ℕ} {f g : Fin n → SpinTest 2}
    (h : SameLaw μ f g) (a : ℝ) : SameLaw (μ.map fun ω => a • ω) f g := by
  have he (v : Fin n → SpinTest 2) :
      (μ.map fun ω => a • ω).toMeasure.map (fun ω j => ω (v j)) =
        (μ.toMeasure.map (fun ω j => ω (v j))).map (fun z => a • z) := by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_pi fun _ => continuous_eval_const _).measurable
        (continuous_const_smul _).measurable,
      Measure.map_map (continuous_const_smul _).measurable
        (continuous_pi fun _ => continuous_eval_const _).measurable]
    rfl
  exact (he f).trans ((congrArg (Measure.map (fun z => a • z)) h).trans (he g).symm)

theorem conformal_map (hc : ConformalLaw μ Δ) (a : ℝ) :
    ConformalLaw (μ.map fun ω => a • ω) Δ := by
  intro n f hf
  constructor
  · intro Q b r hQ hr
    obtain ⟨g,hg,ht⟩ := (hc n f hf).1 Q b r hQ hr
    exact ⟨g,same_map hg a,ht⟩
  intro h
  obtain ⟨g,hg,ht⟩ := (hc n f hf).2 h
  exact ⟨g,same_map hg a,ht⟩

theorem positive_map (hπ : Positive μ Δ) (a : ℝ) :
    Positive (μ.map fun ω => a • ω) Δ := by
  intro I _ j f F hf hF hb
  let G := fun z : I → ℝ => F (a • z)
  have hG : Continuous G := hF.comp (continuous_const_smul a)
  obtain ⟨B,hB⟩ := hb
  have hu (g : I → RealTest) : Continuous (observe j g F) :=
    hF.comp (continuous_pi fun _ => continuous_eval_const _)
  rw [ProbabilityMeasure.toMeasure_map]
  erw [integral_map
    (continuous_const_smul a).measurable.aemeasurable
    ((hu f).mul (hu (kelvin Δ ∘ f))).aestronglyMeasurable]
  exact hπ j f G hf hG ⟨B,fun z => hB (a • z)⟩

theorem magnetic_moment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (c : Spacing) (ψ : RealTest) (n : ℕ) :
    Integrable (fun ω => (magnetic ψ).apply ω ^ n)
      (μ.map fun ω => c.val • ω).toMeasure := by
  obtain ⟨a,ha,hl⟩ := hμ
  let f := fun _ : Fin n => componentTest (N := 2) 0 ψ
  have hi := (Selection.probe_limit_of_tendsto hν hS hp ha hl).2 n f
  simpa only [f,Fin.prod_const,magnetic_apply] using integrable_map_smul μ c.val f hi.1

theorem magnetic_square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (c : Spacing) (ψ : RealTest) :
    (magnetic ψ).square (μ.map fun ω => c.val • ω) :=
  magnetic_moment hν hS hp hμ c ψ 2

theorem magnetic_fourth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (c : Spacing) (ψ : RealTest) :
    Integrable (fun ω => (magnetic ψ).apply ω ^ 4)
      (μ.map fun ω => c.val • ω).toMeasure :=
  magnetic_moment hν hS hp hμ c ψ 4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
