module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Shape
import Mathlib.Tactic.Linarith

/-! Only the conditioning and observer boundaries require
circular supports. Recover their grid circles from the named sets,
without imposing any diameter condition on the three-set union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First

open Set Metric
open Refined.Piece (Edge edge amount Price)
open Refined.Clearance (Family Fine)
open Cap.Twist.Packet (east north supports Grid Shape)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open scoped ENNReal

variable {s w r A C : ℝ} {p c z : ℂ} {N S T O : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {B : VonNeumannAlgebra H}

open Refined.Dyadic (Original Spaced)
open Refined.Section (Allowed Support)
open Refined.Cell (envelope)
variable {E : Set ℂ} {κ : ℝ}

theorem supports (hκ : κ ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (hb : s ≤ 1)
    (hK : Original (envelope κ) E K) (hc : Spaced K s) (hn : K.card ≤ 9)
    (hr : ∀ i ∈ K, ‖i.1‖ ≤ 1 ∧ i.2 ≤ 20)
    (hi : N ⊆ envelope κ) (hj : S ⊆ envelope κ)
    (h₀ : Support (envelope κ) E (2*s) s 12 N)
    (h₁ : Support (envelope κ) E (2*s) s 12 S) :
    ∃ L, Family L s 20 33 ∧ (∀ i ∈ L, ‖i.1‖ ≤ 6) ∧ Edge L N ∧ Edge L S := by
  classical
  obtain ⟨I,hI,hI',he⟩ := Dyadic.exists_extra h₀ hκ hi hK
  obtain ⟨J,hJ,hJ',hf⟩ := Dyadic.exists_extra h₁ hκ hj hK
  let L := K ∪ I ∪ J
  have ht (i : ℂ × ℝ) (hm : i ∈ L) :
      i ∈ K ∨ Allowed (2*s) s i ∧ i.2 ≤ 12 := by
    rcases Finset.mem_union.mp hm with hm|hm
    · exact (Finset.mem_union.mp hm).imp_right (hI' i)
    exact .inr (hJ' i hm)
  have hl : L.card ≤ 33 := by
    have h₂ := Finset.card_union_le K I
    have h₃ := Finset.card_union_le (K ∪ I) J
    unfold L
    omega
  refine ⟨L,⟨hl,?_,?_,?_⟩,?_,(show Edge (K ∪ I) N from he).mono Finset.subset_union_left,
    (show Edge (K ∪ J) S from hf).mono (Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)⟩
  · intro i hi
    rcases ht _ hi with h|h
    · exact hc.1 _ h
    exact (Dyadic.fourth_le hs hb).trans (Dyadic.radius hs h.1)
  · intro i hi
    rcases ht _ hi with h|h
    · exact (hr _ h).2
    exact h.2.trans (by norm_num)
  · exact fun i hi j hj => hc.union hs hb ((ht i hi).imp_right And.left)
      ((ht j hj).imp_right And.left)
  intro i hi
  rcases ht _ hi with h|h
  · exact (hr _ h).1.trans (by norm_num)
  exact Section.axis_norm h.1.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end
