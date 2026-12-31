module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the quadratic test convergence to the actual magnetic law.
Its two-point representation on overlapping compact tests supplies
the integrable cutoff kernel, including the region near coincidence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical Filter QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Recovery.Layer.Match.Pack (Probe)
open scoped Classical Topology

variable {ψ f : RealTest} {Q μ : FieldLaw 2} {M : ℕ} {K : Kernel 2}

def density (K : Kernel 2) (j : Fin 2) (f : RealTest) (x : Point 2 × Point 2) :=
  K 2 (fun _ => j) ![x.1,x.2] * f x.2 * f x.1

theorem pair (h : RepresentsCompactMoments μ K) (j : Fin 2) (hs : HasCompactSupport ⇑f) :
    Integrable (density K j f) ∧
    (∫ ω : Field 2, (ω (componentTest j f))^2 ∂μ.toMeasure) = ∫ x, density K j f x := by
  obtain ⟨hi,he⟩ := h 2 (fun _ => j) (fun _ => f) (fun _ => hs)
  let e : Config 2 2 ≃ᵐ Point 2 × Point 2 := MeasurableEquiv.finTwoArrow
  have h₀ : MeasurePreserving e := volume_preserving_finTwoArrow _
  let D (x : Config 2 2) := K 2 (fun _ => j) x * ∏ i, f (x i)
  have hd (x : Point 2 × Point 2) : D (e.symm x) = density K j f x := by
    change K 2 (fun _ => j) ![x.1,x.2] * (∏ i, f (![x.1,x.2] i)) = _
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,density]
    ring
  refine ⟨((h₀.symm e).integrable_comp_of_integrable hi).congr (.of_forall hd),?_⟩
  have hu : (∫ ω : Field 2, (ω (componentTest j f))^2 ∂μ.toMeasure) = ∫ x, D x := by
    simpa only [mixedMoment,Fin.prod_const] using! he
  rw [hu,← (h₀.symm e).integral_comp e.symm.measurableEmbedding D]
  exact integral_congr_ae (.of_forall hd)

theorem quadratic (h : RepresentsCompactMoments μ K) (hψ : Probe Q ψ) (j : Fin 2)
    (hs : HasCompactSupport ⇑f) (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ)) :
    Tendsto (fun n => ∫ ω : Field 2, (ω (componentTest j (error ψ f M n)))^2 ∂μ.toMeasure)
      atTop (𝓝 0) := by
  let b : ContDiffBump (0 : Point 2) := ⟨(M:ℝ)+1,(M:ℝ)+2,by positivity,by linarith only⟩
  let φ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hφ : HasCompactSupport ⇑φ := b.hasCompactSupport
  have hv (n : ℕ) (x : Point 2) : φ x * error ψ f M n x = error ψ f M n x := by
    rcases le_or_gt ‖x‖ ((M:ℝ)+1) with hx|hx
    · have h₀ : φ x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,dist_zero_right]; exact hx)
      rw [h₀,one_mul]
    rw [show error ψ f M n x = 0 from patch_outside hψ hf hx,mul_zero]
  obtain ⟨B,hB,hb⟩ := patch_bound hψ hs
  refine (slice (v := fun n x => error ψ f M n x) hB
    (fun n => (error ψ f M n).continuous.measurable) (hb M)
    (fun _ hg => weak hψ hs hf hg) (pair h j hφ).1).congr' (.of_forall fun n => ?_)
  refine Eq.trans ?_ (pair h j (compact hψ hf n)).2.symm
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hprod (a b c x y : ℝ) (hx : b*x = x) (hy : c*y = y) :
      a*b*c*x*y = a*x*y := by
    calc
      _ = a*(b*x)*(c*y) := by ring
      _ = _ := by rw [hx,hy]
  exact hprod (K 2 (fun _ => j) ![x.1,x.2]) _ _ _ _ (hv n x.2) (hv n x.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
