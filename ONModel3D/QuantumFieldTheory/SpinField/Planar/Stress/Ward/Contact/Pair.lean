module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow

/-! Reorder the two equal-colour split spins in a three-spin radial word.
The other spins enter only through an exterior vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {p : Point 2}

private def cycle (n : ℕ) : Fin (3+n) ≃ Fin (n+3) :=
  (finCongr (Nat.add_comm 3 n)).trans
    ((Equiv.swap 0 (0 : Fin (n+2)).succ).trans
      (Equiv.swap (0 : Fin (n+2)).succ (0 : Fin (n+1)).succ.succ))

private theorem append_cycle {α : Type} (a b c : α) (y : Fin n → α) :
    Fin.append (Fin.cons a ![b,c]) y = Fin.cons b (Fin.cons c (Fin.cons a y)) ∘ cycle n := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Function.comp_apply, Fin.append_left]
    fin_cases i <;> rfl
  | right i =>
    have he : finCongr (Nat.add_comm 3 n) (Fin.natAdd 3 i) = i.succ.succ.succ := by
      apply Fin.ext
      simp
    simp only [cycle, Function.comp_apply, Equiv.trans_apply, he, Fin.append_right,
      Equiv.swap_apply_def, Fin.succ_inj, Fin.succ_ne_zero, ↓reduceIte, Fin.cons_succ]

private theorem cons_flip {α : Type} (a b : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b v) : Fin (n+2) → α) ∘
      (Equiv.swap 0 (0 : Fin (n+1)).succ) = Fin.cons b (Fin.cons a v) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
    simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_inj,
      Fin.succ_ne_zero, ↓reduceIte, Fin.cons_succ, Fin.cons_zero]

theorem triple_inner (hc : G.IsConformal (fun _ => Δ)) (hz : Good (triple z p))
    (i a : Fin 2) (b : Word) :
    ⟪state G Δ (labels i a) (triple z p), vector G Δ b⟫_ℝ =
      (b.scale Δ)⁻¹ * spin G (b.length + 3) (Fin.cons a (Fin.cons a (Fin.cons i b.label)))
        (Fin.cons p (Fin.cons (-p) (Fin.cons z b.outer))) := by
  have hd : Function.Injective (Fin.append (triple z p) b.outer) :=
    Fin.append_injective_iff.mpr ⟨hz.1, b.outer_distinct,
      fun k j he => ((hz.2.2 k).trans (b.outside j)).ne (congrArg radius he)⟩
  unfold triple at hd
  rw [append_cycle] at hd
  rw [state, dite_eq_left hz, inner_vector hc, pairing_right hc]
  change (b.scale Δ)⁻¹ * spin G (3+b.length) (Fin.append (labels i a) b.label)
    (Fin.append (triple z p) b.outer) = _
  rw [labels, triple, append_cycle, append_cycle, reindex hc _
    (hd.of_comp_right (cycle b.length).surjective)]

theorem triple_reverse (hc : G.IsConformal (fun _ => Δ)) (hz : Good (triple z p))
    (i a : Fin 2) :
    state G Δ (labels i a) (triple z (-p)) = state G Δ (labels i a) (triple z p) := by
  have hn : Good (triple z (-p)) := by
    have he : triple z (-p) = triple z p ∘ Equiv.swap (1 : Fin 3) 2 := by
      funext j
      fin_cases j <;> simp [triple, Equiv.swap_apply_def]
    rw [he]
    exact ⟨hz.1.comp (Equiv.swap _ _).injective, fun _ => hz.2.1 _, fun _ => hz.2.2 _⟩
  refine inner_vector_ext fun b => ?_
  rw [triple_inner hc hn, triple_inner hc hz, neg_neg]
  have hd : Function.Injective (Fin.append (triple z p) b.outer) :=
    Fin.append_injective_iff.mpr ⟨hz.1, b.outer_distinct,
      fun k j he => ((hz.2.2 k).trans (b.outside j)).ne (congrArg radius he)⟩
  unfold triple at hd
  rw [append_cycle] at hd
  have he := reindex hc (Fin.cons a (Fin.cons a (Fin.cons i b.label)))
    (hd.of_comp_right (cycle b.length).surjective)
    (Equiv.swap 0 (0 : Fin (b.length+2)).succ)
  rw [cons_flip, cons_flip] at he
  rw [he]

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
