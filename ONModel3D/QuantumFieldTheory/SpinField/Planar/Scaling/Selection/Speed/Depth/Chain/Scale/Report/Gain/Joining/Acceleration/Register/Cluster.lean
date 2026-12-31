module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Connected parent output implies connected fine input at enlarged
range. An actual child of each title supplies a root, even when
that title represents several small cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

def span (m : ℕ) (H : ℝ) := (H+1)*width m

theorem span_le (hH : 0 ≤ H) (m : ℕ) : H ≤ span m H := by
  have hb : 1 ≤ (width m:ℝ) := by exact_mod_cast width_pos m
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) hb)

theorem distance (hx : x ∈ Block.tile 0 m y) {x' y' : Site}
    (hx' : x' ∈ Block.tile 0 m y') (he : ‖y-y'‖ ≤ H) : ‖x-x'‖ ≤ span m H := by
  have ht := dist_triangle x (Block.center 0 m y) x'
  have hu := dist_triangle (Block.center 0 m y) (Block.center 0 m y') x'
  rw [Block.center_dist,dist_comm (Block.center 0 m y') x'] at hu
  have hb : (width m:ℝ) = 2*m+1 := by simp [width]
  rw [← dist_eq_norm,span]
  linarith only [ht,hu,hb,Block.tile_dist hx,Block.tile_dist hx',
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (width m))]

theorem Packet.root (h : Packet H D) (hy : y ∈ output m D) :
    ∃ x ∈ support D, x ∈ Block.tile 0 m y := by
  obtain ⟨X,hX,hh⟩ := mem_output.mp hy
  obtain ⟨x,hx,he⟩ := child (h.connected _ hX).1 hh
  exact ⟨x,subset_support hX hx,he⟩

open Translation.Vacuum (touch)

def second (m : ℕ) (H : ℝ) := touch (lattice H) (title m)

theorem Cluster.connected (h : Cluster m H D) : (second m H).Connected D :=
  contact_of_union h.2 (fun X hX => title_nonempty m (h.1.connected X hX).1)

theorem Cluster.input (h : Cluster m H D) : Connected (span m H) (support D) := by
  obtain ⟨X,hX⟩ := h.connected.1
  have hH := h.1.nonneg hX
  refine union_of_contact (f := id) h.connected
    (fun _ hY => (h.1.connected _ hY).enlarge (span_le hH m)) ?_
  intro Y hY Z hZ he
  rcases he with rfl|hh
  · obtain ⟨y,hy⟩ := (h.1.connected _ hY).1
    exact ⟨y,hy,y,hy,by rw [sub_self,norm_zero]; exact hH.trans (span_le hH m)⟩
  obtain ⟨i,hi,j,hj,hij⟩ := (contact_iff hH).mp hh
  obtain ⟨y,hy,hy'⟩ := child (h.1.connected _ hY).1 hi
  obtain ⟨z,hz,hz'⟩ := child (h.1.connected _ hZ).1 hj
  exact ⟨y,hy,z,hz,distance hy' hz' hij⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
