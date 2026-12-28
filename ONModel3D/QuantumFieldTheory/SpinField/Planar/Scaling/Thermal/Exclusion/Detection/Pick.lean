module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Pick

/-! Each colour contributes three distinct local components, all
recorded on both sides of the unobserved middle layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Gap.Arm (BondState connected)
open Stress.Fixed.Gap.Arm.Band (ends count record)

variable {A : Finset Site} {s L : ℕ} {ω : BondState A} {i : Fin 2}

def ThreeCrossings (s L : ℕ) (ω : BondState A) (i : Fin 2) : Prop :=
  ∃ x : Fin 3 → Site,
    (∀ j, x j ∈ cubeWall s ∧ ∃ y ∈ cubeWall L, connected ω i (x j) y) ∧
    ∀ j k, j ≠ k → ¬ connected ω i (x j) (x k)

def BadSix (s L : ℕ) (ω : BondState A) : Prop := ∀ i, ThreeCrossings s L ω i

namespace Six

open Stress.Fixed.Gap.Arm.Band (ends_le active_mem hits_inner hits_outer
  record_sub endpoint_mem trans symm)

abbrev Index := Fin 2 × Fin 3 × Bool
abbrev Pick := Index → Site

def choices (s L : ℕ) (ρ : BondState A) : Finset Pick :=
  Fintype.piFinset fun j => ends s L ρ j.1 j.2.2

def Matched (w : Pick) (ω : BondState A) : Prop :=
  ∀ i : Fin 2,
    (∀ b : Fin 3, connected ω i (w (i, b, false)) (w (i, b, true))) ∧
    ∀ j k : Fin 3, j ≠ k → ¬ connected ω i (w (i, j, false)) (w (i, k, false))

theorem card_choices (s L : ℕ) (ρ : BondState A) :
    (choices s L ρ).card ≤ count s L ρ ^ 12 := by
  rw [choices, Fintype.card_piFinset]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun _ _ => ends_le s L ρ _ _)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, show Fintype.card Index = 12 by decide]

private theorem triple (hs : 1 ≤ s) (hL : 64 * s ≤ L) (h : ThreeCrossings s L ω i) :
    ∃ p : Fin 3 → Bool → Site, (∀ b d, p b d ∈ ends s L (record s L ω) i d) ∧
      (∀ b, connected ω i (p b false) (p b true)) ∧
      ∀ j k, j ≠ k → ¬ connected ω i (p j false) (p k false) := by
  obtain ⟨x, hx, hd⟩ := h
  have select (j : Fin 3) : ∃ a ∈ ends s L (record s L ω) i false,
      ∃ b ∈ ends s L (record s L ω) i true, connected ω i (x j) a ∧ connected ω i a b := by
    obtain ⟨hu, y, hv, he⟩ := hx j
    have ha := active_mem hu (hits_inner hs hL hu hv he)
    have hb := active_mem hv (hits_outer hs hL hu hv he)
    have hu' := record_sub (s := s) (L := L) (ω := ω) (i := i) (endpoint_mem hu).2
    have hv' := record_sub (s := s) (L := L) (ω := ω) (i := i) (endpoint_mem hv).2
    exact ⟨_, ha, _, hb, hu', trans (symm hu') (trans he hv')⟩
  choose a ha b hb he hu using select
  refine ⟨fun j d => if d then b j else a j, ?_, hu, ?_⟩
  · intro j d
    cases d
    · exact ha j
    · exact hb j
  · exact fun j k hjk h' => hd j k hjk (trans (he j) (trans h' (symm (he k))))

theorem choose_pairs (hs : 1 ≤ s) (hL : 64 * s ≤ L) (h : BadSix s L ω) :
    ∃ w ∈ choices s L (record s L ω), Matched w ω := by
  choose p hp he using fun i => triple hs hL (h i)
  exact ⟨fun j => p j.1 j.2.1 j.2.2, Fintype.mem_piFinset.mpr fun j => hp _ _ _, he⟩

end Six

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
