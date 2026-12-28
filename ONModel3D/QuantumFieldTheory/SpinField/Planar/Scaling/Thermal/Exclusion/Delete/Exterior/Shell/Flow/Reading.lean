module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Primary

/-! Continuity of a physical stress reading on the punctured shell
is enough for the insertion. Continuity is unnecessary at collisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff
open Stress (Tensor)
open Stress.Fixed (contraction contraction_trace_adjustment)
open Stress.WardFlux.Single (Killing)
open MeasureTheory

variable {x y : Point 2} {ρ t : ℝ} {S : Finset (Point 2)}
    {u : Slots} {G : Slots → ℝ → ℝ} {Q : Point 2 → Tensor}

theorem scale_continuous (ρ t : ℝ) : Continuous (scale ρ t) :=
  (smooth_den 2 (clock_smooth ρ t)).continuous

theorem frame_continuous (h : 0 < scale ρ t x) : ContinuousAt (frame ρ t) x := by
  let n (z : Point 2) := Chart.normal 2 (clock ρ t z) z
  have he : frame ρ t = fun z =>
      (1 - (2 / scale ρ t z) • vecMulVec (n z) (n z)) *
        Stress.reflection (axis 2) := by
    funext z
    rw [frame,Chart.rotor,Stress.reflection,interaction_radius,Chart.normal_sq]
    rfl
  have hn : Continuous n := by
    unfold n Chart.normal
    have hc := (clock_smooth ρ t).continuous
    fun_prop
  rw [he]
  exact (continuousAt_const.sub ((continuousAt_const.div
    (scale_continuous ρ t).continuousAt h.ne').smul
      (hn.matrix_vecMulVec hn).continuousAt)).mul continuousAt_const

theorem read_continuous (h : 0 < scale ρ t x) (hq : ContinuousAt Q (chart ρ t x))
    (B : Tensor) :
    ContinuousAt (fun z => (scale ρ t z)⁻¹ ^ 3 * contraction (Q (chart ρ t z))
      (frame ρ t z * B * (frame ρ t z).transpose)) x := by
  have hc : Continuous (fun z : Tensor × Tensor => contraction z.1 (z.2 * B * z.2.transpose)) := by
    unfold contraction
    fun_prop
  have hp := hq.comp (chart_smooth h).continuousAt
  exact (((scale_continuous ρ t).continuousAt.inv₀ h.ne').pow 3).mul
    (hc.continuousAt.comp (hp.prodMk_nhds (frame_continuous h)))

theorem Primary.regular (hp : Primary G u ρ t Q) (h : Ready ρ t)
    (hq : ∀ x ∈ region (Point 2), x ∉ Packing.sites u → ContinuousAt Q (chart ρ t x)) :
    Regular G u t := by
  intro j x hx hn
  refine (read_continuous (h.scale_pos hx) (hq _ hx hn)
    (Matrix.single j.1 j.2 1)).congr_of_eventuallyEq ?_
  have hr : IsOpen (region (Point 2)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hr.mem_nhds hx, (Packing.sites u).finite_toSet.isClosed.isOpen_compl.mem_nhds hn]
    with y hy he
  exact hp y hy he j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
