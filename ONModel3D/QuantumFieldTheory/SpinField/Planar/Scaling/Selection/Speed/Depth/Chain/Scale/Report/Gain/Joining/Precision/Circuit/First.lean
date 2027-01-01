module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Single

/-! Recover every active and padded child used by the calibration rule from the marked degree-one coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open Turn
open Draw (Marked Mark output choices mem_choices Covers)
open Letter.Period.Magnetic.Packing (Grid)
open Cluster (child child_output child_mem child_injective)
variable (x : Bundle.Pair F u r)

theorem single_sum (q : ℝ) {y : Site} (hc : Covers m H {y} S) :
    ∑ e ∈ choices m H S {y}, Draw.price e.1 • single g η x q {y} e.1 =
      ∑ i : Grid m, Raise.part g η q x (Register.mem_fiber.mp (child_mem g y i)).1
        (child_output y i) := by
  have he : Draw.fiber m H y 1 ⊆ choices m H S {y} := by
    rw [← single_fiber g hc]
    exact filter_subset _ _
  refine Eq.trans (sum_subset he ?_).symm ?_
  · intro e h hn
    have hs : size e.1 ≠ 1 := fun hs => hn ((single_fiber g hc) ▸ mem_filter.mpr ⟨h,hs⟩)
    rw [single,dite_eq_right (fun h => hs h.2.2),smul_zero]
  conv => lhs; rw [Draw.fiber_one,sum_sigma,Cluster.children g,sum_image (child_injective m y).injOn]
  refine sum_congr rfl fun i _ => ?_
  have hi := (Register.mem_fiber.mp (child_mem g y i)).1.1
  change ∑ _ : Mark (child y i), Draw.price (child y i) • single g η x q {y} (child y i) = _
  rw [← sum_smul,Draw.price_total hi,one_smul,single_child]

theorem single_absent (q : ℝ) (S : Finset (Finset Site)) (hY : Y.card ≠ 1) :
    ∑ e ∈ choices m H S Y, Draw.price e.1 • single g η x q Y e.1 = 0 :=
  sum_eq_zero fun e _ => by rw [single_zero g η x q hY,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
