module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend convergence of plane predictions from cylinders to arbitrary square-integrable readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open Separation.Transfer (Square)
open scoped Topology

open Critical QFTInfra.Foundation
open Strong.Magnetic (info)
open Strong.Exterior (Cylinder)

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {U : Set (Point 2)} {X : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}

theorem Realization.extend (r : Realization ρ ν μ π G F)
    (J : Set.Iic (inferInstanceAs (MeasurableSpace (Field 2))))
    (hu : ∀ Y, Cylinder U Y → Square ρ (fun n => ν[Y ∘ F n | I] ∘ π n)
      (μ.toMeasure[Y | J.val] ∘ G))
    (hm : AEStronglyMeasurable[info U] X μ.toMeasure)
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν)
    (hx : Square ρ (fun n => Z n ∘ π n) (X ∘ G)) :
    Square ρ (fun n => ν[Z n | I] ∘ π n) (μ.toMeasure[X | J.val] ∘ G) := by
  refine ⟨(hX.condExp (m := J.val) one_le_two).comp_measurePreserving r.field,
    fun n => ((hZ n).condExp (m := I) one_le_two).comp_measurePreserving (r.mesh n),?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 33 := by positivity
  obtain ⟨Y,hY,he⟩ := dense hm hX hd
  filter_upwards [hx.limit.eventually_lt_const hd, (r.square hY).limit.eventually_lt_const hd,
    (hu Y hY).limit.eventually_lt_const hd] with n hz hy hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (Strong.Extension.compare (r.mesh n) r.field I J.val (hZ n)
    (hY.memLp_comp ν (r.measurable n)) hX (hY.memLp μ.toMeasure)
    hz he hy hp).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
