module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second moment of a fixed block is one mixed moment on
the joined list of its tests. No spatial separation between entries
of that list is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open scoped BoundedContinuousFunction
variable {G : I → Reference.Source} {P : I → FieldLaw 2} {B : ℝ}

theorem joint_bound (hG : ∀ᶠ i in l, Reference.Generates (G i) (P i))
    (hp : Spherical.PowerBound l G) (Q : FieldLaw 2) (b : Block) :
    ∃ C : ℝ, (∫ ω, b.value ω ^ 2 ∂Q.toMeasure) ≤ C ∧
      ∀ᶠ i in l, (∫ ω, b.value ω ^ 2 ∂(P i).toMeasure) ≤ C := by
  obtain ⟨C,hC⟩ := Spherical.mixed_bound hG hp _ (b.join b).tests
  refine ⟨max (∫ ω, b.value ω ^ 2 ∂Q.toMeasure) C,le_max_left _ _,?_⟩
  filter_upwards [hC] with i hi
  refine le_max_of_le_right ?_
  have he (ω) : b.value ω^2 = (b.join b).value ω := by rw [Block.value_join,sq]
  simp_rw [he]
  exact (le_abs_self _).trans hi

theorem unclip (b : Block) (hQ : Collision.HasProducts Q)
    (hG : ∀ᶠ i in l, Reference.Generates (G i) (P i)) (hp : Spherical.PowerBound l G)
    {X : Field 2 → ℝ} {Y : I → Field 2 → ℝ}
    (hx : Measurable X) (hy : ∀ i, Measurable (Y i)) (hB : 0 ≤ B)
    (hb : ∀ ω, |X ω| ≤ B) (hu : ∀ᶠ i in l, ∀ ω, |Y i ω| ≤ B)
    (ht : ∀ U : Field 2 →ᵇ ℝ, Tendsto (fun i => ∫ ω, Y i ω * U ω ∂(P i).toMeasure) l
      (𝓝 (∫ ω, X ω * U ω ∂Q.toMeasure))) :
    Tendsto (fun i => ∫ ω, Y i ω * b.value ω ∂(P i).toMeasure) l
      (𝓝 (∫ ω, X ω * b.value ω ∂Q.toMeasure)) := by
  obtain ⟨C,hC,hC'⟩ := joint_bound hG hp Q b
  have h₀ : Tendsto (fun t : ℝ => B*(C/t)) atTop (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      ((tendsto_id (α := ℝ)).const_div_atTop C).const_mul B
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h₁ : 0 < ε/3 := by linarith
  obtain ⟨L,hL,hL'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h₀.eventually (gt_mem_nhds h₁))).exists
  have h₂ := (cost b hQ hL hx hB hb hC).trans_lt hL'
  filter_upwards [hu,hG,hC',Metric.tendsto_nhds.mp (ht (clipped b hL)) _ h₁] with i hi hg hc' hh
  have h₃ := (cost b (Spherical.products hg) hL (hy i) hB hi hc').trans_lt hL'
  rw [← Real.dist_eq] at h₂ h₃
  rw [dist_comm] at h₂
  exact (dist_triangle _ (∫ ω, Y i ω * clipped b hL ω ∂(P i).toMeasure) _).trans_lt
    ((add_lt_add h₃ ((dist_triangle _ (∫ ω, X ω * clipped b hL ω ∂Q.toMeasure) _).trans_lt
      (add_lt_add hh h₂))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
