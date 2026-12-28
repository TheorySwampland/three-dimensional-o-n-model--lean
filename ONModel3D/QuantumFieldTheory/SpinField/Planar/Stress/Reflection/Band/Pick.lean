module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Endpoint

/-! A two-color crossing with two components in each color selects eight recorded endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

variable {A : Finset Site} {s L : ℕ} {ω ρ : BondState A} {i : Fin 2}

/-- The index specifies the color, which of its two connections, and
the inner or outer endpoint of that connection. -/
abbrev Index := Fin 2 × Bool × Bool
abbrev Pick := Index → Site

def ends (s L : ℕ) (ρ : BondState A) (i : Fin 2) (b : Bool) : Finset Site :=
  if b then active ρ i L (L / 2) else active ρ i s (2 * s)

def count (s L : ℕ) (ρ : BondState A) : ℕ :=
  ∑ i : Fin 2, ∑ b : Bool, (ends s L ρ i b).card

def choices (s L : ℕ) (ρ : BondState A) : Finset Pick :=
  Fintype.piFinset fun j => ends s L ρ j.1 j.2.2

def Matched (w : Pick) (ω : BondState A) : Prop :=
  ∀ i : Fin 2,
    (∀ b : Bool, connected ω i (w (i, b, false)) (w (i, b, true))) ∧
    ¬ connected ω i (w (i, false, false)) (w (i, true, false))

theorem ends_le (s L : ℕ) (ρ : BondState A) (i : Fin 2) (b : Bool) :
    (ends s L ρ i b).card ≤ count s L ρ := by
  exact (Finset.single_le_sum (f := fun b => (ends s L ρ i b).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun i => ∑ b, (ends s L ρ i b).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem card_choices (s L : ℕ) (ρ : BondState A) :
    (choices s L ρ).card ≤ count s L ρ ^ 8 := by
  rw [choices, Fintype.card_piFinset]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun _ _ => ends_le s L ρ _ _)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, show Fintype.card Index = 8 by decide]

private theorem crossing_ends (hs : 1 ≤ s) (hL : 64 * s ≤ L) {x z : Site}
    (hx : x ∈ cubeWall s) (hz : z ∈ cubeWall L) (h : connected ω i x z) :
    ∃ a ∈ ends s L (record s L ω) i false, ∃ b ∈ ends s L (record s L ω) i true,
      connected ω i x a ∧ connected ω i a b := by
  have h₁ := active_mem hx (hits_inner hs hL hx hz h)
  have h₂ := active_mem hz (hits_outer hs hL hx hz h)
  have hx' := record_sub (s := s) (L := L) (ω := ω) (i := i) (endpoint_mem hx).2
  have hz' := record_sub (s := s) (L := L) (ω := ω) (i := i) (endpoint_mem hz).2
  exact ⟨_, h₁, _, h₂, hx', trans (symm hx') (trans h hz')⟩

private theorem two_pairs (hs : 1 ≤ s) (hL : 64 * s ≤ L) (h : TwoCrossings s L ω i) :
    ∃ p : Bool → Bool → Site, (∀ b d, p b d ∈ ends s L (record s L ω) i d) ∧
      (∀ b, connected ω i (p b false) (p b true)) ∧
      ¬ connected ω i (p false false) (p true false) := by
  obtain ⟨x, hx, y, hy, hxy, ⟨u, hu, hxu⟩, v, hv, hyv⟩ := h
  obtain ⟨a, ha, b, hb, hxa, hab⟩ := crossing_ends hs hL hx hu hxu
  obtain ⟨c, hc, d, hd, hyc, hcd⟩ := crossing_ends hs hL hy hv hyv
  refine ⟨fun j k => if j then (if k then d else c) else (if k then b else a), ?_, ?_, ?_⟩
  · intro j k
    cases j <;> cases k
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · intro j
    cases j
    · exact hab
    · exact hcd
  · exact fun hh => hxy (trans hxa (trans hh (symm hyc)))

theorem choose_pairs (hs : 1 ≤ s) (hL : 64 * s ≤ L) (h : Bad s L ω) :
    ∃ w ∈ choices s L (record s L ω), Matched w ω := by
  choose p hp he using fun i => two_pairs hs hL (h i)
  exact ⟨fun j => p j.1 j.2.1 j.2.2, Fintype.mem_piFinset.mpr fun j => hp _ _ _, he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
