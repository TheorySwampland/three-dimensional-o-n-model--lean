module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Separate

/-! Apply the Fourier identity to a table of independent private
letters. The active sites are read from a common finite array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step

open Finset Report
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J Θ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype Θ]


variable {m : ℕ} {K : Reference.Channel (width m) A} {C d r : ℝ}
    {P : Fourier m A Θ d C} {mark : Fin 2 → A → ℝ}

def active (p : Site → Law A) (mark : Fin 2 → A → ℝ)
    (s : Active m r) (j : Fin s.val.card → Mode A) :=
  ∏ i, (p (site s.val i).val).mean (fun a => read mark a (j i))

theorem expectation (h : P.Realizes K mark r) (p : Site → Law A) (a : A) :
    (Law.array (fun i : ↥K.cell => p i.val)).mean (fun y => (K.rule y).mass a) =
      ∑ θ, ∑ s : Active m r, ∑ j, P.coefficient a θ s.val j * active p mark s j := by
  let : Nonempty A := ⟨a⟩
  let S := K.cell ∪ box m
  let e : ↥K.cell ↪ ↥S := ⟨fun i => ⟨i.val,mem_union_left _ i.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun t : ↥S => t.val) he)⟩
  let u (s : Active m r) : Fin s.val.card ↪ ↥S :=
    ⟨fun i => ⟨(site s.val i).val,mem_union_right _ (site s.val i).property⟩,
      fun _ _ he => site_inj _ (Subtype.ext (congrArg (fun t : ↥S => t.val) he))⟩
  let W := fun i : ↥S => p i.val
  let full (y : ↥S → A) (x : Site) := if hx : x ∈ S then y ⟨x,hx⟩ else a
  have he (y : ↥S → A) : (fun j : ↥K.cell => full y j.val) = y ∘ e :=
    funext fun j => dite_eq_left (mem_union_left _ j.property)
  have hx (y : ↥S → A) (s : Active m r) (j : Fin s.val.card → Mode A) :
      observable mark (full y) s.val j = ∏ i, read mark ((y ∘ u s) i) (j i) :=
    prod_congr rfl fun i _ => congrArg (fun b => read mark b (j i))
      (dite_eq_left (mem_union_right _ (site s.val i).property))
  have hi (y : ↥S → A) := h.identity (full y) a
  simp_rw [he] at hi
  refine (Letter.Packet.Field.Overlap.marginal W e (fun y => (K.rule y).mass a)).symm.trans ?_
  simp_rw [hi,Law.mean_sum,Law.mean_const_mul]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  refine congrArg (P.coefficient a θ s.val j * ·) ?_
  simp_rw [fun y => hx y s j]
  exact (Letter.Packet.Field.Overlap.marginal W (u s) (fun y => ∏ i, read mark (y i) (j i))).trans
    (Law.array_factor (W ∘ u s) (fun i b => read mark b (j i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step
end
