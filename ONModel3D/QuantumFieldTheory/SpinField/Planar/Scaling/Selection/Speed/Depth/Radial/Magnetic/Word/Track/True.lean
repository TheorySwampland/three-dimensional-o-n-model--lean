module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Center

/-! Place the translated complete report on the same initial sheet as the local interaction terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

variable (hS : S ⊆ box (2*D)) (P : Place D (a.cost h) N m) (hH : a.cost h ≤ N)
local notation "Ω" => Full A A m (a.cost h) N
local notation "R" => Meet.Terminal.rule hc

theorem identity [Nonempty A] (hz : P.z = width m • a.z)
    (w : Word (Word A m) N) (y : Word A (a.cost h)) :
    (transition R (extract hH w)).mass y =
      (report hs).mass (crop hS (P.portion w)) (code A a h y) := by
  let c := Classical.arbitrary A
  let x : Ω := (fun _ => c,w)
  have he := equivalent hc hs (Survey.world c P x) y
  have hf : (fun i : ↥S => Survey.world c P x i.val) = crop hS (P.portion w) :=
    funext fun i => Survey.world_view c P x ⟨i.val,Critical.Cut.box_subset
      (by omega : 2*D ≤ 4*D) (hS i.property)⟩
  rw [hf] at he
  refine Eq.trans ?_ he.symm
  change ∏ i : ↥(box (a.cost h)), (R i.val (extract hH w i)).mass (y i) = _
  refine prod_congr rfl fun i _ => ?_
  rw [Survey.rooted_shift hc]
  change _ = (R i.val (fun j => Survey.world c P x
    (width m • a.z + Recovery.Layer.Band.Tree.child m i.val j))).mass (y i)
  rw [← hz,Survey.world_block c P x ⟨i.val,Critical.Cut.box_subset hH i.property⟩]
  rfl

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
local notation "Q" => Cross.actual R q.toMeasure hH

theorem gate (hq : Homogeneous q) (hz : P.z = width m • a.z) :
    Gate Q P.view (fun x => code A a h x.1) q hS (report hs) := by
  have hi := Cross.original_push P R hq hH
  intro g
  let W := fun v : Survey.Sheet D A => ∑ o, (report hs).mass (crop hS v) o * g (v,o)
  have ht := hi W
  rw [Fintype.sum_prod_type,sum_comm]
  refine Eq.trans ?_ (ht.trans ?_)
  · refine sum_congr rfl fun w _ => ?_
    rw [show W (P.portion w) = _ from (Equiv.sum_comp (code A a h)
      (fun z => (report hs).mass (crop hS (P.portion w)) z * g (P.portion w,z))).symm]
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Cross.actual,identity hc hs hS P hH hz,mul_assoc]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [Kernel.law,Kernel.along,Function.comp_apply,W,mul_sum,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
