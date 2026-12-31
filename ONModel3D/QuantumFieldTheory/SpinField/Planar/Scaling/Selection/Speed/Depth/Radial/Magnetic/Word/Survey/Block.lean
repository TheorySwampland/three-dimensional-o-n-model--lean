module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Outer

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Support

/-! The row iteration on a translated annulus is exactly the
private tree computation. The proof keeps every output position
and every leaf address. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Meet
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} (hc : Mixing.Interior K)

open Recovery.Layer.Band.Tree (power extent child child_child group grid outer combine)
open Recovery.Letter (Word)
open Finset

def rooted (t : ℕ) (x : Site → A) (i : Site) :=
  power (Terminal.rule hc) t i (x ∘ child (extent m t) i)

set_option maxHeartbeats 800000 in
theorem rooted_succ (t : ℕ) (x : Site → A) :
    rooted hc (t+1) x = Tree.push (Terminal.rule hc) (rooted hc t x) := by
  funext i
  change (Law.array fun j : ↥(box m) => power (Terminal.rule hc) t (child m i j)
    (group A m (extent m t) (x ∘ child (combine m (extent m t)) i) j)).bind (Terminal.rule hc i) =
    (Law.array fun j : ↥(box m) => rooted hc t x (child m i j)).bind (Terminal.rule hc i)
  apply congrArg (fun p : Law (Word A m) => p.bind (Terminal.rule hc i))
  apply congrArg Law.array
  funext j
  apply congrArg (power (Terminal.rule hc) t (child m i j))
  funext d
  exact congrArg x (child_child i j d).symm

theorem rooted_eq (t : ℕ) (x : Site → A) :
    (Tree.push (Terminal.rule hc))^[t] (drawOne K x) = rooted hc t x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,rooted_succ]

def offset (u : Site) (L : ℕ) : ↥(outer (L/2) L) ≃ ↥(ring u L) where
  toFun i := ⟨u + i.val,mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  invFun j := ⟨j.val - u,mem_sdiff.mpr ((ring_mem _ _ _).mp j.property)⟩
  left_inv i := Subtype.ext (add_sub_cancel_left u i.val)
  right_inv j := Subtype.ext (show u + (j.val-u) = j.val by rw [add_comm,sub_add_cancel])

theorem ring_mass (t : ℕ) (x : Site → A) (u : Site) (L : ℕ)
    (o : ↥(ring u L) → A) :
    (rows K (ring u L) t (fun j => x j.val)).mass o =
      ∏ i : ↥(outer (L/2) L), (rooted hc t x (u + i.val)).mass (o (offset u L i)) := by
  rw [report_law hc,rooted_eq]
  exact ((offset u L).prod_comp (fun i => (rooted hc t x i.val).mass (o i))).symm

theorem rooted_shift (t : ℕ) (x : Site → A) (u i : Site) :
    rooted hc t x (u+i) = power (Terminal.rule hc) t i
      (fun j => x (width (extent m t) • u + child (extent m t) i j)) := by
  rw [rooted,Letter.Packet.Field.power_constant hc t (u+i) i]
  refine congrArg (power (Terminal.rule hc) t i) (funext fun j => ?_)
  rw [Function.comp_apply,child,smul_add,add_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
