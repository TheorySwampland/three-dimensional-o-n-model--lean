module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Separate

/-! Conditioning on the retained coarse letters ignores all fine sites outside their channel support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {X Y Z A : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype A] [Nonempty A]

theorem array_avoids {b : X → Z} (P : X → I → Law A) (e : J ↪ I)
    (h : ∀ x y, b x = b y → ∀ j, P x (e j) = P y (e j)) :
    Avoids (jointWeight p fun x => Law.array (P x)) Prod.fst (b ∘ Prod.fst)
      ((fun y : I → A => y ∘ e) ∘ Prod.snd) := by
  intro x y z he
  rw [input_event,input_event]
  let g (u : J → A) : ℝ := if u = x.2 ∘ e then 1 else 0
  have hp : P y.1 ∘ e = P z.1 ∘ e := funext (h y.1 z.1 he)
  refine congrArg C ?_
  calc
    _ = (Law.array (P y.1)).mean (fun u => g (u ∘ e)) := by
      apply congrArg (Law.array (P y.1)).mean
      funext u
      by_cases h' : u ∘ e = x.2 ∘ e <;> simp [g,h']
    _ = (Law.array (P z.1)).mean (fun u => g (u ∘ e)) := by
      rw [Letter.Packet.Field.Overlap.marginal _ e g,
        Letter.Packet.Field.Overlap.marginal _ e g,hp]
    _ = _ := by
      apply congrArg (Law.array (P z.1)).mean
      funext u
      by_cases h' : u ∘ e = x.2 ∘ e <;> simp [g,h']

open Reference
variable {d : ℕ} {M : Channel d A} {S T D U : Finset Site}

theorem avoids_block (p : Law (↥U → A)) (hv : M.support T ⊆ U)
    (ht : S ⊆ T) (hd : D ⊆ U) (h : M.support S ⊆ D) :
    Avoids (jointWeight p (Meet.Taylor.kernel hv)) Prod.fst
      (Meet.Reading.project hd ∘ Prod.fst) (Meet.Reading.project ht ∘ Prod.snd) := by
  let e : ↥S ↪ ↥T := ⟨fun i => ⟨i.val,ht i.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun j : ↥T => j.val) he)⟩
  let P (x : ↥U → A) (i : ↥T) := M.rule (Meet.Reading.project hv x ∘ M.address i)
  refine array_avoids p (b := Meet.Reading.project hd) P e ?_
  intro x y he i
  unfold P
  refine congrArg M.rule (funext fun j => ?_)
  exact congrFun he ⟨(M.address i j).val,h (M.address i j).property⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
