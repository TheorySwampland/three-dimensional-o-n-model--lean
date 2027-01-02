module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position

/-! The north chart maps concatenation of the actual planar legs to multiplication. A slot with zero legs has exactly the unit value even after repricing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network Network.Flow Spherical
open Spherical.Projection.Registration (Model vacuum)
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank)
open Letter.Period.Magnetic.Placement (Layout stack place)
open Slot (Mass Local point)
open scoped Classical

variable {κ : Type} {F G : Frame κ}
    {u b s r c : ℝ} {θ : Wide} {k : ℕ} {M : Model F}

local notation "north₀" => Graph.single Atlas.north Atlas.north_norm
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

def atom (M : Model F) (r c : ℝ) (w : Flow.Family) :=
  c ^ count w.2 • project M r (M.raw r (north₀ w))

theorem atom_unit {w : Flow.Family} (hw : w.1 = 0) : atom M r c w = 1 := by
  let _ : IsEmpty (Fin w.1) := by rw [hw]; infer_instance
  have hc : count w.2 = 0 := sum_of_isEmpty _
  have hi : inventory (north₀ w) = inventory vacuum := by
    rw [inventory_vacuum]
    funext i
    exact sum_of_isEmpty (ι := Fin w.1) _
  rw [atom,hc,pow_zero,one_smul,atom_eq M r hi,project_unit]

theorem inventory_join (w z : Flow.Family) :
    inventory (north₀ (join w z)) = inventory (north₀ w) + inventory (north₀ z) := by
  funext x
  change (∑ i : Fin (w.1 + z.1),
      if (Fin.append w.2 z.2 i,Atlas.north) = x then (1:ℕ) else 0) =
    (∑ i : Fin w.1, if (w.2 i,Atlas.north) = x then (1:ℕ) else 0) +
    (∑ i : Fin z.1, if (z.2 i,Atlas.north) = x then (1:ℕ) else 0)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem atom_join (w z : Flow.Family) :
    atom M r c (join w z) = atom M r c w * atom M r c z := by
  have he := (inventory_join w z).trans (inventory_union (north₀ w) (north₀ z)).symm
  rw [atom,atom,atom,count_join,pow_add,atom_eq M r he,← combine_raw,project_product,
    smul_mul_assoc,mul_smul_comm,mul_smul]

theorem atom_stack (w : Fin k → Flow.Family) :
    atom M r c (stack w) = ∏ i, atom M r c (w i) := by
  induction k with
  | zero =>
    rw [prod_of_isEmpty]
    exact atom_unit rfl
  | succ k ih =>
    rw [stack,atom_join,Fin.prod_univ_succ,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
