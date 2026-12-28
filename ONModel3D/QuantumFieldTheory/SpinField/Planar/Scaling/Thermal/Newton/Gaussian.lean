module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Local
import NonGaussianQFT.GaussianMoment

/-! A moving row with Newton covariance has the Wick recursion in its
original box normalization. In particular its fourth cumulant vanishes
on every diagonal test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical MeasureTheory OrderedPhase ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (fourth_moment_eq_of_gaussianLaw)

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.wick (h : InWindow D P) (hn : Newton P) : Wick.Realized P :=
  ⟨h.momentData, fun v _ f g => h.harmonic hn v f g,
    fun f g => h.cluster f g, h.centered, h.local_moment hn⟩

theorem InWindow.gaussian (h : InWindow D P) (hn : Newton P) (f : SpinTest 2) :
    IsGaussian (P.toMeasure.map (fun ω => ω f)) :=
  (h.wick hn).isGaussian f

theorem InWindow.fourth (h : InWindow D P) (hn : Newton P) (f : SpinTest 2) :
    (∫ ω, ω f ^ 4 ∂P.toMeasure) = 3 * (∫ ω, ω f ^ 2 ∂P.toMeasure) ^ 2 := by
  have hx : Measurable (fun ω : Field 2 => ω f) := (continuous_eval_const f).measurable
  exact fourth_moment_eq_of_gaussianLaw
    ⟨hx.aemeasurable, IsGaussian.eq_gaussianReal _ (h.gaussian hn f)⟩ (h.centered f)

theorem InWindow.vanishing_fourth (h : InWindow D P) (hn : Newton P) (e : SpinSpace 2)
    (f : RealTest) :
    NonGaussian.fourthCumulant P e (fun _ => f) = 0 := by
  have h₄ := h.fourth hn (NonGaussian.directionalTest e f)
  simp only [NonGaussian.fourthCumulant, NonGaussian.wickSum, Fin.prod_const, ← sq, h₄]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
