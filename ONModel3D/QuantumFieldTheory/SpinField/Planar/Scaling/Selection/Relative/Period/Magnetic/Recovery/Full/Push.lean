module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Turn

/-! Internal signed rotations commute with local products on arbitrary normal measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Slot (Mass point)
open Placement (Layout stack place)
open Mark.Orbit (push permute polarity)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Signed)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u : ℝ} {k : ℕ} (g : Signed (Fin 2))

theorem permute_stack (w : Fin k → Family) :
    permute g (stack w) = stack (fun i => permute g (w i)) := by
  induction k with
  | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  | succ k ih => rw [stack,stack,permute_join,ih]

theorem polarity_stack (w : Fin k → Family) :
    polarity g (stack w) = ∏ i, polarity g (w i) := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact Fin.prod_univ_zero (fun i => if (Placement.empty.2 i).marks = 0 then g.sign (Placement.empty.2 i).pin.2.2 else 1)
  | succ k ih => rw [stack,polarity_join,ih,Fin.prod_univ_succ]

variable (L : Layout F q u k)

theorem permute_local (x : Fin k → Slot.Local F q) :
    Mark.Orbit.turn g (L.assemble x) = L.assemble (fun i => Mark.Orbit.turn g (x i)) := by
  apply Subtype.ext
  change permute g (stack (L.families x)) = _
  rw [permute_stack]
  refine congrArg stack (funext fun i => Sigma.ext rfl (heq_of_eq (funext fun j => ?_)))
  let f := Initial.Place.act (L.center i,L.scale i)
  change Mark.Orbit.changeItem g (f ((x i).val.2 j)) = f (Mark.Orbit.changeItem g ((x i).val.2 j))
  cases (x i).val.2 j <;> rfl

theorem polarity_local (x : Fin k → Slot.Local F q) :
    polarity g (L.assemble x).val = ∏ i, polarity g (x i).val := by
  change polarity g (stack (L.families x)) = _
  rw [polarity_stack]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  let f := Initial.Place.act (L.center i,L.scale i)
  let b (a : Item) := if a.marks = 0 then g.sign a.pin.2.2 else 1
  change b (f ((x i).val.2 j)) = b ((x i).val.2 j)
  cases (x i).val.2 j <;> rfl

theorem push_product (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (Y : Fin k → Mass F q) :
    push g (L.product η hA hq Y) = L.product η hA hq (fun i => push g (Y i)) := by
  have h₁ : Seed.Normal (fun x => push g (L.product η hA hq x)) :=
    fun t y i => Initial.product_tested L η hA hq y i (Mark.Orbit.pull g t)
  have h₂ : Seed.Normal (fun x => L.product η hA hq (fun i => push g (x i))) := by
    intro t y i
    have he (a : Mass F q) : (fun l => push g (Function.update y i a l)) =
        Function.update (fun l => push g (y l)) i (push g a) := by
      funext l
      by_cases hl : l = i <;> simp [hl]
    simp_rw [he]
    obtain ⟨p,hp⟩ := Initial.product_tested L η hA hq (fun l => push g (y l)) i t
    exact ⟨Mark.Orbit.pull g p,fun a => hp (push g a)⟩
  refine Seed.Normal.ext η h₁ h₂ (fun x => ?_) Y
  simp only [Function.comp_def,Mark.Orbit.push_point]
  rw [L.product_point,Mark.Orbit.push_point,permute_local,polarity_local,
    (L.product η hA hq).map_smul_univ (fun i => polarity g (x i).val)
      (fun i => point η (Mark.Orbit.turn g (x i))),L.product_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
