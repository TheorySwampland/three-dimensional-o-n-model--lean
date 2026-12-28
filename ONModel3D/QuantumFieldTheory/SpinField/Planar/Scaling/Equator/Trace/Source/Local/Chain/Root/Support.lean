module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Region

/-! A compact matrix potential needs only the physical centers
within a fixed enlargement of its supporting box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

open Filter
open scoped Topology

variable {A : Stokes.Potential} {d : ℝ} {p : Point 2}

def Supported (A : Stokes.Potential) (d : ℝ) :=
  ∀ i j y, d ≤ ‖y‖ → A i j y = 0

def carrier (d : ℝ) : Set (Point 2) := {y | ‖y‖ ≤ d + 2}

theorem Supported.velocity (ha : Supported A d) (hp : d < ‖p‖) :
    field (Stokes.velocity A) p = 0 := by
  have hd (i j) : fderiv ℝ (A i j) p = 0 := by
    have hz : ⇑(A i j) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with y hy
      exact ha i j y hy.le
    rw [hz.fderiv_eq, fderiv_const_apply]
  funext i
  simp [field, Stokes.velocity_apply, hd]

theorem Supported.motion (ha : Supported A d) (hp : p ∉ carrier d) :
    Stokes.motion A p = 0 := by
  have h : d + 2 < ‖p‖ := not_le.mp hp
  have hf : Flat (field (Stokes.velocity A)) p 0 0 := by
    intro y hy
    have he := sub_eq_zero.mp (norm_le_zero_iff.mp hy)
    subst y
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact ha.velocity (lt_trans (by linarith : d < d + 2) hz)
  exact hf.jet _ (by simp)

theorem Supported.line (ha : Supported A d) (hp : p ∉ carrier d) (q : Point 2) :
    Stokes.cutLine A p q = 0 := by
  have h : d + 2 < ‖p‖ := not_le.mp hp
  unfold Stokes.cutLine
  split
  next hr =>
    have hn : ‖q - p‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact (Collision.norm_le_radius _).trans hr
    unfold Stokes.line
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hs : ‖p + t • (q-p) - p‖ ≤ 1 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hn
    have hy : d ≤ ‖p + t • (q-p)‖ := by
      rw [norm_sub_rev] at hs
      linarith only [h, hs, norm_le_norm_sub_add p (p + t • (q-p))]
    have hz : field (Stokes.axial A) (p + t • (q-p)) = 0 := by
      funext i
      fin_cases i <;> simp [Stokes.axial, field, ha _ _ _ hy]
    simp only [hz, zero_dotProduct]
  next => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
