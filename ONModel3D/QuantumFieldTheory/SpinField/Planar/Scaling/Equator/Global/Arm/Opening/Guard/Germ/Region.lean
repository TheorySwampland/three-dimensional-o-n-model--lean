module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Independent.Orthogonal

/-! # Local readings lie in the space of magnetic products

Every square-integrable reading of an open region is a limit in square mean of
polynomials in compactly supported magnetic tests of that region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical MeasureTheory QFTInfra.Foundation
open Scaling.FirstZero (RegularLaw)
open Recovery.Strong.Magnetic (info info_le Window)
open Recovery.Separation.Independent (orthogonal)
open Planar.Current.Lattice.Unique
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (memLp_exp inner_toLp)
open Stress.Multiple.Expansion.Window (Block)
open scoped InnerProductSpace

variable {μ : FieldLaw 2} {U : Set (Point 2)} {X : Field 2 → ℝ}

/-- One vector test split into its two components. -/
def pairBlock (f : SpinTest 2) : Block :=
  ⟨2, id, fun i => projectTest (N := 2) i f⟩

theorem pairBlock_within {f : SpinTest 2} (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ U) :
    Within U (pairBlock f) := fun i =>
  ⟨hasCompactSupport_projectTest hf _, (tsupport_projectTest_subset (N := 2) i f).trans hs⟩

theorem pairBlock_blend (f : SpinTest 2) : blend (pairBlock f) (fun _ => 1) = f := by
  unfold blend
  simp only [one_smul]
  exact sum_component_project f

theorem mem_region (hm : RegularLaw μ) (hX : Measurable[info U] X)
    (hx : MemLp X 2 μ.toMeasure) : hx.toLp X ∈ regionSpace hm.products U := by
  have hc : IsClosed (regionSpace hm.products U : Set (Space μ)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← hc.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [inner_toLp]
  refine orthogonal (fun f hf => ?_) (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
    (fun f => ?_) hX hx
  · refine (memLp_exp hm hf).mono' (continuous_eval_const f).rexp.aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  · have ha := pairBlock_within f.property.1 f.property.2
    have h := (Submodule.mem_orthogonal _ _).mp hu _ (exponential_mem hm ha fun _ => 1)
    rw [real_inner_comm, exponential, inner_toLp] at h
    simpa only [pairBlock_blend] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
