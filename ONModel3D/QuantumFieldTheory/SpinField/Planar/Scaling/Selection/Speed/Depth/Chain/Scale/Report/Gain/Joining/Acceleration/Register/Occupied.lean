module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Cluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second adjacency relation is the contact gas of the titles.
The parent output of a connected group is connected, including
when the group is a singleton. -/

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

theorem singleton_connected (hH : 0 ≤ H) (x : Site) : Connected H {x} := by
  refine ⟨singleton_nonempty _,fun U V hu hv he => ?_⟩
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have ha : i ∈ ({x} : Finset Site) := he.symm ▸ mem_union_left V hi
  have hb : j ∈ ({x} : Finset Site) := he.symm ▸ mem_union_right U hj
  exact ⟨i,hi,j,hj,by rw [mem_singleton.mp ha,mem_singleton.mp hb,sub_self,norm_zero]; exact hH⟩

theorem title_connected (h : Connected H X) (hH : 1 ≤ H) (hb : H ≤ width m) :
    Connected H (title m X) := by
  rw [title]
  split
  · exact singleton_connected (zero_le_one.trans hH) _
  rw [← biUnion_singleton]
  refine union_of_contact (connected h) (fun i _ => singleton_connected (zero_le_one.trans hH) _) ?_
  intro i hi j hj he
  have he' : ‖i-j‖ ≤ H := he.elim
    (fun h => by rw [h,sub_self,norm_zero]; exact zero_le_one.trans hH) id
  exact ⟨_,mem_singleton_self _,_,mem_singleton_self _,
    (Block.tile_near (Block.index_mem _ _ _) (Block.index_mem _ _ _) (he'.trans hb)).trans hH⟩

theorem Packet.cluster (h : Packet H D) (hH : 1 ≤ H) (hb : H ≤ width m)
    (he : (second m H).Connected D) : Cluster m H D := by
  have ht := fun X hX => title_connected (h.connected X hX) hH hb
  refine ⟨h,union_of_contact he ht ?_⟩
  intro X hX Y hY hXY
  rcases hXY with rfl|hc
  · obtain ⟨i,hi⟩ := (ht _ hX).1
    exact ⟨i,hi,i,hi,by rw [sub_self,norm_zero]; exact zero_le_one.trans hH⟩
  exact (contact_iff (zero_le_one.trans hH)).mp hc

theorem singleton_cluster (h : Connected H X) (hH : 1 ≤ H) (hb : H ≤ width m) :
    Cluster m H {X} := by
  refine ⟨⟨fun Z hz => (mem_singleton.mp hz).symm ▸ h,?_⟩,?_⟩
  · intro U hU V hV hne
    exact False.elim (hne ((mem_singleton.mp hU).trans (mem_singleton.mp hV).symm))
  rw [output,singleton_biUnion]
  exact title_connected h hH hb

theorem Geometry.positive (h : Geometry m H r u δ) : 0 < H := by linarith only [h.range]

theorem Geometry.wide (h : Geometry m H r u δ) : 54*H ≤ width m := by
  have hb : δ*width m ≤ (1/10:ℝ)*width m :=
    mul_le_mul_of_nonneg_right h.thin (Nat.cast_nonneg _)
  linarith only [h.large,div_nonneg h.radius h.step.le,hb,Nat.cast_nonneg (α := ℝ) (width m)]

theorem Geometry.one (h : Geometry m H r u δ) : 1 ≤ H := by linarith only [h.range]

theorem Geometry.fits (h : Geometry m H r u δ) : H ≤ width m := by
  linarith only [h.positive,h.wide]

theorem Geometry.broad (h : Geometry m H r u δ) : 3 ≤ (width m:ℝ) := by
  linarith only [h.range,h.fits]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
