module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Series
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear

/-! Handle both the scalar parameter and the vector input.
Outside the neighborhood of convergence we only require
agreement on the real slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem extend_germ [CompleteSpace F] {f : E → F} (h : AnalyticAt ℝ f 0) :
    ∃ g : Hull E → Hull F, AnalyticAt ℂ g 0 ∧
      ∀ x, g (embed E x) = embed F (f x) := by
  classical
  obtain ⟨u,hu,he⟩ := germ h
  let g := fun z : Hull E => if imag E z = 0 then embed F (f (real E z)) else u z
  refine ⟨g,hu.congr ?_,fun x => ?_⟩
  · have ht : Tendsto (real E) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (real E).continuous.tendsto 0
    filter_upwards [ht.eventually he] with z hz
    by_cases hi : imag E z = 0
    · have hh := decompose z
      rw [hi,map_zero,smul_zero,add_zero] at hh
      rw [hh] at hz
      exact hz.trans (ite_eq_left hi).symm
    exact (ite_eq_right hi).symm
  simp only [g,imag_embed,ite_true,real_embed]

def join (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℂ × Hull E →L[ℂ] Hull (ℝ × E) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (embed (ℝ × E) (1,0))).coprod
    (extend (ContinuousLinearMap.inr ℝ ℝ E))

theorem join_embed (t : ℝ) (x : E) : join E (t,embed E x) = embed (ℝ × E) (t,x) := by
  change (t:ℂ) • embed (ℝ × E) (1,0) +
    extend (ContinuousLinearMap.inr ℝ ℝ E) (embed E x) = _
  have hh : (t:ℂ) • embed (ℝ × E) (1,0) = t • embed (ℝ × E) (1,0) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) t (embed (ℝ × E) (1,0))).symm
  rw [hh,← map_smul,extend_embed,← map_add]
  exact congrArg (embed (ℝ × E)) (Prod.ext (by simp) (by simp))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
