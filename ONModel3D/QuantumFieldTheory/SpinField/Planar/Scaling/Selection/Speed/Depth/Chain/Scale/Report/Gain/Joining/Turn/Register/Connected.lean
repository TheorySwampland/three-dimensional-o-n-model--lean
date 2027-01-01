module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Mark

/-! Connectivity in the parent graph forces that of the fine support
after increasing the separation radius. This holds for each assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


open Translation.Vacuum (touch)
open Acceleration.Register (lattice contact_iff contact_of_union union_of_contact span_le)

def second (m : ℕ) (H : ℝ) (a : Mark D) := touch (lattice H) (title m a)

variable {a : Mark D}

theorem Cluster.connected (h : Cluster m H a) : (second m H a).Connected D :=
  contact_of_union h.2 (fun _ hX => title_nonempty m a hX)
theorem Cluster.input (h : Cluster m H a) : Connected (span m H) (support D) := by
  obtain ⟨X,hX⟩ := h.connected.1
  have hH := h.1.nonneg hX
  refine union_of_contact (f := id) h.connected
    (fun _ hY => (h.1.connected _ hY).enlarge (span_le hH m)) ?_
  intro Y hY Z hZ he
  rcases he with rfl|hh
  · obtain ⟨y,hy⟩ := (h.1.connected _ hY).1
    exact ⟨y,hy,y,hy,by rw [sub_self,norm_zero]; exact hH.trans (span_le hH m)⟩
  obtain ⟨i,hi,j,hj,hij⟩ := (contact_iff hH).mp hh
  obtain ⟨y,hy,hy'⟩ := child hY hi
  obtain ⟨z,hz,hz'⟩ := child hZ hj
  exact ⟨y,hy,z,hz,Register.distance hy' hz' hij⟩


theorem Cluster.bounded (h : Cluster m H a) (hy : y ∈ output m a) :
    support D ⊆ region m H y (size D) := by
  obtain ⟨a,ha,hc⟩ := root hy
  have hH := h.1.nonneg (mem_output.mp hy).choose_spec.1
  intro x hx
  have hd := h.input.diam (hH.trans (Register.span_le hH m)) hx ha
  rw [h.1.support_card] at hd
  let z := Block.center 0 m y
  have hh : ‖x-z‖ ≤ (m:ℝ)+size D*span m H := by
    rw [← dist_eq_norm,add_comm]
    exact (dist_triangle _ a _).trans (add_le_add (by rw [dist_eq_norm]; exact hd)
      (Block.tile_dist hc))
  exact mem_image.mpr ⟨x-z,Critical.mem_box_norm.mpr (hh.trans (Nat.le_ceil _)),sub_add_cancel _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
