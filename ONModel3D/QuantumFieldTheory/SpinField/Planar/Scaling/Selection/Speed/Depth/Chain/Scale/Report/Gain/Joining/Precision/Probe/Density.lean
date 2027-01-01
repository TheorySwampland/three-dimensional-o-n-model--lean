module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Projection

/-! Pass a closed linear relation on exterior powers to every Borel function of finitely many windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
variable (H : Submodule ℝ (Magnetic μ)) (hc : IsClosed (H : Set (Magnetic μ)))
    (hp : ∀ (f : Window U) (n : ℕ), (memLp_power hm.products f.val n).toLp _ ∈ H)

include hc hp

theorem relation {J : Type} [Fintype J] (f : J → Window U) {G : (J → ℝ) → ℝ}
    (hG : Measurable G) (hY : MemLp (fun ω => G (fun i => ω (f i).val)) 2 μ.toMeasure) :
    hY.toLp _ ∈ H := by
  rw [← hc.submodule_topologicalClosure_eq,← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [inner_toLp]
  refine integral_mul_eq_zero (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
    (X := fun ω i => ω (f i).val) (Measurable.of_eval fun _ => (continuous_eval_const _).measurable)
    ?_ ?_ ?_ hG hY
  · intro L
    obtain ⟨g,hg⟩ := projection f L
    simp_rw [hg]
    exact memLp_exp hm g.property.1
  · intro L n
    obtain ⟨g,hg⟩ := projection f L
    simp_rw [hg]
    exact memLp_power hm.products g.val n
  intro L n
  obtain ⟨g,hg⟩ := projection f L
  simp_rw [hg]
  rw [← inner_toLp u (memLp_power hm.products g.val n),real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp hu _ (hp g n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
