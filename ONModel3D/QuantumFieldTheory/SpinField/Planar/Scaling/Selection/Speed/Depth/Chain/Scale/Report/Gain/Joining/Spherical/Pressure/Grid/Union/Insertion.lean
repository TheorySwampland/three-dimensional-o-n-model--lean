module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Support

/-! One insertion on either of two separated supports becomes the
same physical row on their union, at the width for the combined degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

open Relabel
open Pressure.Convolution (Pulls)
open Global.Seed (Program Placed)

open Spherical.Projection
open Spherical.Projection.Registration (pool_count pool_length pool_extent)
open Real (exp)

variable {c : Wide}

theorem atom_on (b : Wide) {x : W} (hx : Located x) : On x.1.seen (atom b x) := by
  intro T hT
  rw [atom,map_smul,_root_.smul_apply,N.eval_dirac,hT x hx rfl,smul_zero]

namespace Region

variable {L : Cell n → Global.Kernel (Cell n) Unit M n}
    (d : Program a θ B L r (3*M.radius))
    (q : Region M n) {x y : Surface.State (Cell n) Unit M n}
    (hx : Inside q.left x) (hy : Inside q.right y)
    {u : Wide} (hl : a.val ≤ u.val)
    (hab : u.val ≤ b.val) (hac : u.val ≤ c.val)

include d hx hy hl hab hac

theorem insert_left (hb : b.val ≤ θ.val) {p : Y} (hp : p ∈ q.left) (i : ℕ) :
    view M n (q.product u b c (row L p b i x) (atom c y)) =
      view M n (row L p u i (joined x y)) := by
  have hs := row_on d p b i hx.1
  have ht := atom_on c hy.1
  have hr := row_on d p u i (q.joined_located hx hy)
  have he : (insert p x.1.seen) ∪ y.1.seen = insert p (joined x y).1.seen := by
    change _ = insert p (x.1.seen ∪ y.1.seen)
    ext j
    simp only [mem_union,mem_insert,or_assoc]
  refine (q.product_on hab hac hs ht).same (r := r) (he.symm ▸ hr) d.size d.loss hl ?_
  have hp' : insert p x.1.seen ⊆ q.left := insert_subset hp hx.2
  rw [q.product_release hab hac hs ht d.size d.loss hl r hp' hy.2,
    release_atom d.size d.loss c r (hl.trans hac),Convolution.project_product,
    release_row d (hl.trans hab) hb,release_row d hl (hab.trans hb)]
  exact (d.separate p i x y (joined x y) hx.1 hy.1 (q.joined_located hx hy)
    (q.apart.restrict hp' hy.2) rfl (q.joined_inventory hx hy)).symm

theorem insert_right (hc : c.val ≤ θ.val) {p : Y} (hp : p ∈ q.right) (i : ℕ) :
    view M n (q.product u b c (atom b x) (row L p c i y)) =
      view M n (row L p u i (joined x y)) := by
  have hs := atom_on b hx.1
  have ht := row_on d p c i hy.1
  have hr := row_on d p u i (q.joined_located hx hy)
  have he : x.1.seen ∪ (insert p y.1.seen) = insert p (joined x y).1.seen := by
    change _ = insert p (x.1.seen ∪ y.1.seen)
    ext j
    simp only [mem_union,mem_insert,or_left_comm]
  refine (q.product_on hab hac hs ht).same (r := r) (he.symm ▸ hr) d.size d.loss hl ?_
  have hp' : insert p y.1.seen ⊆ q.right := insert_subset hp hy.2
  rw [q.product_release hab hac hs ht d.size d.loss hl r hx.2 hp',
    release_atom d.size d.loss b r (hl.trans hab),Convolution.project_product,
    release_row d (hl.trans hac) hc,release_row d hl (hac.trans hc),mul_comm]
  exact (d.separate p i y x (joined x y) hy.1 hx.1 (q.joined_located hx hy)
    (q.apart.flip.restrict hp' hx.2) (union_comm ..)
    ((q.joined_inventory hx hy).trans (add_comm ..))).symm

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
