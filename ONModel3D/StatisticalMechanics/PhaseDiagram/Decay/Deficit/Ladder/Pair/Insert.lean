module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Pick

/-! The coefficient of a product with one or two homogeneous terms on the left, written as
an insertion into the old table. Each copy of the old table comes with its own order.
See positive/insert.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series
open Walk (Entry Joint)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Pick)

variable {V : Type} {d l k : ℕ} {F G : Form V}

/-- A homogeneous term supported on the left. -/
def Left (d : ℕ) (F : Form V) : Prop :=
  ∀ a b S, F a b S ≠ 0 → On true S ∧ #S = d

/-- A homogeneous coefficient measured with no slots on the opposite side. -/
def atom (d : ℕ) (F : Form V) (x : Fin d → V) : ℝ := value F ⟨d,x⟩ ⟨0,Fin.elim0⟩

theorem left_piece (d : ℕ) (F : Form V) : Left d (piece true d F) := by
  intro a b S h
  by_contra h1
  exact h (ite_eq_right h1)

theorem Left.mul (hF : Left d F) (hG : Left l G) : Left (d+l) (F*G) := by
  intro a b S h
  by_contra h1
  apply h
  rw [Pi.mul_apply, Pi.mul_apply, Series.mul_apply]
  refine sum_eq_zero fun U hU => ?_
  by_cases hf : F a b U = 0
  · rw [hf, zero_mul]
  by_cases hg : G a b (S \ U) = 0
  · rw [hg, mul_zero]
  obtain ⟨f1,f2⟩ := hF a b U hf
  obtain ⟨g1,g2⟩ := hG a b (S \ U) hg
  refine False.elim (h1 ⟨fun i hi => ?_,?_⟩)
  · by_cases hu : i ∈ U
    · exact f1 i hu
    · exact g1 i (mem_sdiff.mpr ⟨hi,hu⟩)
  · have hsub := mem_powerset.mp hU
    rw [card_sdiff_of_subset hsub] at g2
    have h2 := card_le_card hsub
    omega

/-- There are no steps from a negative order. -/
theorem Left.short (hF : Left d F) (G : Form V) (a b : Entry V) (ha : a.1 < d) :
    value (F*G) a b = 0 := by
  rw [value, Pi.mul_apply, Pi.mul_apply, Series.mul_apply]
  refine sum_eq_zero fun S _ => ?_
  have h : F a b S = 0 := by
    by_contra h
    obtain ⟨h1,h2⟩ := hF a b S h
    have h3 := card_le_left h1
    rw [Fintype.card_fin, h2] at h3
    omega
  rw [h, zero_mul]

theorem Natural.selected (hF : Natural F) (S : Pick d k) (x : Fin (d+k) → V) (b : Entry V) :
    F ⟨d+k,x⟩ b (S.1.map Function.Embedding.inl) = atom d F (S.split x).1 := by
  have h := congrFun (hF ⟨d+k,x⟩ b S.fresh (Insert.Pick.empty b.1)) univ
  rw [pull, S.fresh_pair] at h
  have h1 : (b.2 ∘ Insert.Pick.empty b.1 : Fin 0 → V) = Fin.elim0 := by
    funext i; exact i.elim0
  rw [h1] at h
  exact h

theorem Natural.remaining (hG : Natural G) (S : Pick d k) (x : Fin (d+k) → V) (b : Entry V) :
    G ⟨d+k,x⟩ b (univ \ S.1.map Function.Embedding.inl) = value G ⟨k,(S.split x).2⟩ b := by
  have h := congrFun (hG ⟨d+k,x⟩ b S.old (Function.Embedding.refl _)) univ
  rw [pull, S.old_pair] at h
  exact h

/-- The sum over choices of `d` new slots. -/
theorem insert_left (hF : Natural F) (hG : Natural G) (h : Left d F)
    (x : Fin (d+k) → V) (b : Entry V) :
    value (F*G) ⟨d+k,x⟩ b =
      ∑ S : Pick d k, atom d F (S.split x).1 * value G ⟨k,(S.split x).2⟩ b := by
  rw [value, Pi.mul_apply, Pi.mul_apply, Series.mul_apply]
  let A := fun S : Finset (Fin (d+k) ⊕ Fin b.1) => F ⟨d+k,x⟩ b S * G ⟨d+k,x⟩ b (univ \ S)
  refine Eq.trans ?_ ((sum_picks A).trans (sum_congr rfl fun S _ =>
    congrArg₂ (· * ·) (hF.selected S x b) (hG.remaining S x b)))
  symm
  refine sum_subset (filter_subset _ _) fun S hS hS' => ?_
  have h0 : F ⟨d+k,x⟩ b S = 0 := by
    by_contra h0
    exact hS' (mem_filter.mpr ⟨hS,h _ _ _ h0⟩)
  simp only [A, h0, zero_mul]

/-- When the factor is itself the product of two low tables, the remaining inner sum has
cardinality depending only on the two low degrees. -/
theorem atom_product (hF : Natural F) (hG : Natural G) (h : Left d F)
    (x : Fin (d+l) → V) :
    atom (d+l) (F*G) x =
      ∑ S : Pick d l, atom d F (S.split x).1 * atom l G (S.split x).2 :=
  insert_left hF hG h _ _

theorem atom_piece (d : ℕ) (F : Form V) (x : Fin d → V) :
    atom d (piece true d F) x = atom d F x := by
  have h1 : On true (univ : Finset (Fin d ⊕ Fin 0)) := by
    rintro (i | i) _
    · rfl
    · exact i.elim0
  have h2 : #(univ : Finset (Fin d ⊕ Fin 0)) = d := by simp
  exact ite_eq_left ⟨h1,h2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
