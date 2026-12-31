module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Occupied

/-! Exactly one packet of size one contributes for each
child of a parent. This is a bijection of finite sets, prior
to any summation of the corresponding graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (fiber mem_fiber constant)
local notation "Input" => ℝ × Pair F u r

open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Register (fine)
open Lag (Cut Collar)
variable {γ : ℝ} {y x : Site} {w : Collar F u r (r*δ/10) a}

def child (y : Site) (i : Grid m) : Finset (Finset Site) := {{width m • y + i.val}}

theorem child_injective (m : ℕ) (y : Site) : Function.Injective (child (m := m) y) := by
  intro i j he
  exact Subtype.ext (add_left_cancel (Finset.singleton_injective (Finset.singleton_injective he)))

theorem child_output (y : Site) (i : Grid m) : output m (child y i) = {y} := by
  have he : Stress.Fixed.Construction.Mesh.Root.Block.index 0 m (width m • y + i.val) = y :=
    (Bundle.lattice m).same i y
  rw [child,Register.output,singleton_biUnion,Register.title_singleton,he]

theorem singleton_size (hd : D.card = 1) (hs : size D = 1) :
    ∃ x : Site, D = {{x}} := by
  obtain ⟨X,rfl⟩ := card_eq_one.mp hd
  rw [Register.size,sum_singleton] at hs
  obtain ⟨x,rfl⟩ := card_eq_one.mp hs
  exact ⟨x,rfl⟩

theorem child_of_mem (hD : D ∈ fiber m H y 1) : ∃ i : Grid m, child y i = D := by
  obtain ⟨hc,hy,hs⟩ := mem_fiber.mp hD
  have hl := (size_lower hc.1).trans_eq hs
  have hd : D.card = 1 := le_antisymm hl (positive_degree hc)
  obtain ⟨x,rfl⟩ := singleton_size hd hs
  rw [Register.output,singleton_biUnion,Register.title_singleton,mem_singleton] at hy
  have hm := (Stress.Fixed.Construction.Mesh.Root.Block.mem_tile).mpr hy.symm
  rw [Stress.Fixed.Construction.Mesh.Root.Block.tile,
    Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,
    Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box] at hm
  refine ⟨⟨x-width m • y,Critical.mem_box_norm.mpr hm⟩,?_⟩
  exact congrArg (fun t : Site => ({ {t} } : Finset (Finset Site)))
    (show width m • y + (x-width m • y) = x by rw [add_comm,sub_add_cancel])

include g in
theorem child_mem (y : Site) (i : Grid m) : child y i ∈ fiber m H y 1 := by
  refine mem_fiber.mpr ⟨Register.singleton_cluster
    (Register.singleton_connected g.geometry.positive.le _) g.geometry.one g.geometry.fits,?_,?_⟩
  · rw [child_output,mem_singleton]
  rw [child,Register.size,sum_singleton,card_singleton]

include g in
theorem children (y : Site) :
    fiber m H y 1 = univ.image (child (m := m) y) := by
  ext D
  constructor
  · intro hD
    obtain ⟨i,he⟩ := child_of_mem hD
    exact mem_image.mpr ⟨i,mem_univ _,he⟩
  intro hD
  obtain ⟨i,_,rfl⟩ := mem_image.mp hD
  exact child_mem g y i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
