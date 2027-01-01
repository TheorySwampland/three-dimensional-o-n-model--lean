module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! For a fixed separated list the normalized product converges to the point
value uniformly over all choices of sufficiently small individual widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (interaction_radius radius_smul radius_pos)
open Critical.Interaction (Kernel UnitTwoPoint)
open Insertion.Radial (state Good inv_radius axisTime radius_axisTime)
open Chain.Scale.Report.Gain.Joining
open Spherical (Hall Data)
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped RealInnerProductSpace Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ L : ℝ} {i : Fin 2}
    {x y : Point 2} {X Y : Config 2 1} (s : Data μ K δ)

open Recovery.Layer.Match
open Multiple.Expansion.Window (Valid placeTest placeTest_apply placeTest_support placeTest_compact window)
open Shear.Net.Window (mass)
variable {ψ φ : RealTest} {Q : FieldLaw 2} {r : Spacing}

open Spherical.Cell (spin)
open Finset
variable {n : ℕ} {d : Fin n → Fin 2} {r₀ : Fin n → Spacing}
    {x₀ : Config 2 n} {D : Fin n → ℝ} {Y₀ ε : ℝ}

include s in
theorem smooth_limit (hs : Spherical.Smooth K) (hψ : Pack.Probe Q ψ) (d : Fin n → Fin 2)
    (hx : Function.Injective x₀) (hD : ∀ j, 0 < D j) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t : Fin n → ℕ, (∀ j, N ≤ t j) →
      |(∫ ω, ∏ j, smooth ψ δ (D j) (x₀ j) (zoom (t j)) (d j) ω ∂μ.toMeasure) -
        weightedKernel K δ d D x₀| ≤ ε := by
  have hk := (hs n d).continuousOn.continuousAt
    ((Fixed.Construction.isOpen_injective_config n).mem_nhds hx)
  have hc : ContinuousAt (weightedKernel K δ d D) x₀ := continuousAt_const.mul hk
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.tendsto_nhds.mp hc.tendsto ε hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (zoom_zero.eventually_le_const hr)
  refine ⟨N,fun t ht => smooth_estimate s hψ d x₀ (fun j => zoom (t j)) hD ?_⟩
  intro X hX
  have he : X ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall,dist_pi_le_iff hr.le]
    intro j
    rw [dist_eq_norm]
    exact (Collision.norm_le_radius _).trans ((hX j).trans (hN _ (ht j)))
  exact (Real.dist_eq _ _).symm.trans_le (hball he).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
