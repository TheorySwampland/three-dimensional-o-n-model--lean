module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exterior

/-! A finite record's linear projections retain compact support in the same open exterior. -/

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

theorem sum_window {J : Type} (f : J → Window U) (c : J → ℝ) (s : Finset J) :
    ∃ g : Window U, g.val = ∑ j ∈ s, c j • (f j).val := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨0,HasCompactSupport.zero,by simp⟩,sum_empty.symm⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    rw [sum_insert hi,← hg]
    refine ⟨⟨c i • (f i).val + g.val,((f i).property.1.smul_left (f := fun _ => c i)).add g.property.1,?_⟩,rfl⟩
    exact (tsupport_add ⇑(c i • (f i).val) ⇑g.val).trans
      (Set.union_subset ((tsupport_smul_subset_right (fun _ => c i) ⇑(f i).val).trans
        (f i).property.2) g.property.2)

theorem projection {J : Type} [Fintype J] (f : J → Window U) (L : StrongDual ℝ (J → ℝ)) :
    ∃ g : Window U, ∀ ω : Field 2, L (fun i => ω (f i).val) = ω g.val := by
  obtain ⟨g,hg⟩ := sum_window f (fun i => L (Pi.single i 1)) univ
  refine ⟨g,fun ω => ?_⟩
  rw [hg,map_sum,← L.sum_comp_single]
  refine sum_congr rfl fun i _ => ?_
  have he : Pi.single i (ω (f i).val) = ω (f i).val • (Pi.single i 1 : J → ℝ) := by
    rw [← Pi.single_smul,smul_eq_mul,mul_one]
  change L (Pi.single i (ω (f i).val)) = _
  rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
