module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Slice
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small open cells around the origin of spacetime, and smears of vectors with
values in a closed real subspace. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event)
open Critical.Rotation (Plane)
open Local (Moves spread)
open Margin (location)
open UniqueCFT.Geometry.Wedge (Point ofSpaceTime)
open Equator.Loop.Time (Lower.Surface.slice)
open scoped Topology ContDiff

/-- The event of a spacetime point. -/
@[expose] def lower (x : Point) : Event := ((x.2.2-x.1)/2,!₂[(x.2.2+x.1)/2,x.2.1])

theorem lower_location (p : Event) : lower (location 0 p) = p := by
  refine Prod.ext ?_ ?_
  · simp [lower,location,ofSpaceTime]
  · ext i
    fin_cases i <;> simp [lower,location,ofSpaceTime]

theorem location_lower (x : Point) : location 0 (lower x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [lower,location,ofSpaceTime]
    ring
  · simp [lower,location,ofSpaceTime]
  · simp [lower,location,ofSpaceTime]
    ring

theorem location_add (p q : Event) : location 0 (p+q) = location 0 p + location 0 q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [location,ofSpaceTime] <;> ring

theorem lower_add (x : Point) (p : Event) : lower (x + location 0 p) = lower x + p := by
  rw [← location_lower x,← location_add,lower_location,location_lower]

theorem lower_continuous : Continuous lower := by
  refine Continuous.prodMk (by fun_prop) ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact (by fun_prop : Continuous fun x : Point => (x.2.2+x.1)/2)
  · exact (by fun_prop : Continuous fun x : Point => x.2.1)

/-- The points whose events have norm below the radius. -/
@[expose] def cell (δ : ℝ) : Set Point := lower ⁻¹' Metric.ball 0 δ

theorem cell_open (δ : ℝ) : IsOpen (cell δ) := Metric.isOpen_ball.preimage lower_continuous

theorem cell_move {δ δ' : ℝ} {x : Point} (hx : x ∈ cell δ) {p : Event} (hp : ‖p‖ + δ ≤ δ') :
    x + location 0 p ∈ cell δ' := by
  have h₁ : ‖lower x‖ < δ := mem_ball_zero_iff.mp hx
  rw [cell,mem_preimage,mem_ball_zero_iff,lower_add]
  exact (norm_add_le _ _).trans_lt (by linarith only [h₁,hp])

theorem slice_cell {δ : ℝ} {z : ℂ} (hz : ‖z‖ < δ) : Lower.Surface.slice 0 z ∈ cell δ := by
  have h : lower (Lower.Surface.slice 0 z) = (0,!₂[z.im,z.re]) := by
    refine Prod.ext ?_ ?_
    · simp [lower,Lower.Surface.slice,ofSpaceTime]
    · ext i
      fin_cases i <;> simp [lower,Lower.Surface.slice,ofSpaceTime]
  have h₁ : ‖(!₂[z.im,z.re] : Plane)‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq,Complex.norm_def,Complex.normSq_apply,Fin.sum_univ_two]
    congr 1
    simp
    ring
  rw [cell,mem_preimage,mem_ball_zero_iff,h]
  refine max_lt ?_ (h₁.trans_lt hz)
  rw [norm_zero]
  exact (norm_nonneg z).trans_lt hz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {U : Event → E →L[ℂ] E} {f : Event → ℝ}

/-- A smear of vectors of a closed real subspace stays there. -/
theorem spread_closed (h : Moves U C) (hf : Continuous f) (hc : HasCompactSupport f) (K : ClosedSubmodule ℝ E)
    {x : E} (hx : ∀ p ∈ tsupport f, U p x ∈ K) : spread U f x ∈ K := by
  have : IsClosed (K.toSubmodule : Set E) := K.isClosed
  let π : E →L[ℝ] E ⧸ K.toSubmodule := K.toSubmodule.mkQL
  have h₁ (p : Event) : π ((f p : ℂ) • U p x) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero K.toSubmodule).mpr ?_
    by_cases hp : p ∈ tsupport f
    · rw [Complex.coe_smul]
      exact K.toSubmodule.smul_mem _ (hx p hp)
    · rw [image_eq_zero_of_notMem_tsupport hp,Complex.ofReal_zero,zero_smul]
      exact K.toSubmodule.zero_mem
  rw [h.spread_apply hf hc]
  refine (Submodule.Quotient.mk_eq_zero K.toSubmodule).mp ?_
  change π (∫ p, (f p : ℂ) • U p x) = 0
  rw [← π.integral_comp_comm (h.integrable hf hc x)]
  simp only [h₁,integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
