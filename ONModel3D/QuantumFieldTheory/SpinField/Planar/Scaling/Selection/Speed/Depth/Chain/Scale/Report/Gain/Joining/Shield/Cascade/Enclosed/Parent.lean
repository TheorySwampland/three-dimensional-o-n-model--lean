module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! A finite product inside the parent remains a cylinder of the parent. Strict continuum growth becomes the required lattice inequality on the same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
    {X : ι → Field 2 → ℝ} {u : ι → ℝ} {A : ℝ}

theorem parent_cylinder {c : Point 2} {v V : Spacing} {F : Field 2 → ℝ}
    (hx : ∀ i, Exterior.Cylinder {w | Critical.Interaction.radius (w - x i) < (r i).val} (X i))
    (hf : Exterior.Cylinder {w | Critical.Interaction.radius (w-c) < v.val} F)
    (hv : v.val ≤ V.val) (hin : ∀ i, (r i).val + Critical.Interaction.radius (x i-c) ≤ V.val) :
    Exterior.Cylinder {w | Critical.Interaction.radius (w-c) < V.val} (F * ∏ i, X i) := by
  refine (hf.mono (fun _ h => lt_of_lt_of_le h hv)).mul
    (Exterior.Cylinder.prod Finset.univ (fun i _ => (hx i).mono ?_))
  intro w hw
  exact (Network.Mobius.radius_sub_le w (x i) c).trans_lt
    ((add_lt_add_of_lt_of_le (show Critical.Interaction.radius (w - x i) < (r i).val from hw) le_rfl).trans_le
      (hin i))

theorem expand_extent (ha : Vanishing a) {V L : Spacing} {t : ℝ} (ht : t*V.val < L.val) :
    ∀ᶠ k in atTop, t*(extent (a k) V:ℝ) ≤ extent (a k) L := by
  filter_upwards [((round_radius ha V).const_mul t).eventually_lt (round_radius ha L) ht]
    with k hk
  rw [mul_left_comm] at hk
  exact (mul_le_mul_iff_right₀ (a k).property).mp hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
