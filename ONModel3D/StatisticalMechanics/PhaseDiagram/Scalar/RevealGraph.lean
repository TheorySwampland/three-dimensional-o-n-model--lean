module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealHit
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The revealed component reaches every queried block. If it cannot
advance, it is the full component, by the first missing edge argument
in continuity/scalar-variance/finite.md, lines 77–88. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal

variable {V E ι : Type*}

/-- The vertices reachable from any source in the exterior. -/
def cluster (G : SimpleGraph V) (B : Set V) : Set V :=
  {x | ∃ y ∈ B, G.Reachable y x}

theorem cluster_subset_of_stop {G H : SimpleGraph V} {B : Set V} {U : ι → Set V}
    {D : Finset ι}
    (hdrop : ∀ ⦃u v⦄, G.Adj u v → H.Adj u v ∨ ∃ c ∈ D, u ∈ U c)
    (hstop : ∀ c ∈ D, ¬∃ u ∈ U c, u ∈ cluster H B) :
    cluster G B ⊆ cluster H B := by
  rintro x ⟨y, hy, h⟩
  refine ⟨y, hy, ?_⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | @tail u v _ huv ih =>
    rcases hdrop huv with hadj | ⟨c,hc,hu⟩
    · exact ih.trans hadj.reachable
    · exact (hstop c hc ⟨u,hu,y,hy,ih⟩).elim

variable [DecidableEq E]

/-- Suppress just the unrevealed Bernoulli coordinates. -/
def mask (T : ι → Finset E) (D : Finset ι) (ω : E → Bool) (e : E) : Bool :=
  if e ∈ D.biUnion T then false else ω e

theorem mask_le (T : ι → Finset E) (D : Finset ι) (ω : E → Bool) : mask T D ω ≤ ω := by
  intro e
  unfold mask
  split
  · exact Bool.false_le _
  · exact le_rfl

theorem mask_eq {T : ι → Finset E} {D : Finset ι} {ω τ : E → Bool}
    (h : ∀ e, e ∉ D.biUnion T → ω e = τ e) : mask T D ω = mask T D τ := by
  funext e
  unfold mask
  split
  · rfl
  · exact h e (by assumption)

variable {T : ι → Finset E} {C : Finset ι}

omit [DecidableEq E] in
theorem connect_of_path {G : (E → Bool) → SimpleGraph V} {U : ι → Set V} {x : V}
    {P : Set V} (hpath : ∀ ω, ∀ y ∈ P, (G ω).Reachable y x)
    (hvisit : ∀ c ∈ C, ∃ y ∈ P, y ∈ U c)
    (hlinked : ∀ c ∈ C, ∀ ω ∈ opened (T c), ∀ u ∈ U c, ∀ v ∈ U c, (G ω).Reachable u v) :
    ∀ c ∈ C, ∀ ω ∈ opened (T c), ∀ u ∈ U c, (G ω).Reachable u x := by
  intro c hc ω ho u hu
  obtain ⟨v,hv,hv'⟩ := hvisit c hc
  exact (hlinked c hc ω ho u hu v hv').trans (hpath ω v hv)

theorem graph_le [Fintype E] [DecidableEq ι] {p : ℝ} {b : ℕ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : (C : Set ι).PairwiseDisjoint T) (hb : ∀ c ∈ C, (T c).card ≤ b)
    (G : (E → Bool) → SimpleGraph V) (B : Set V) (U : ι → Set V) (x : V)
    (hm : Monotone G)
    (hdrop : ∀ D ⊆ C, ∀ ω, ∀ ⦃u v⦄, (G ω).Adj u v →
      (G (mask T D ω)).Adj u v ∨ ∃ c ∈ D, u ∈ U c)
    (hconnect : ∀ c ∈ C, ∀ ω ∈ opened (T c), ∀ u ∈ U c, (G ω).Reachable u x) :
    prob p {ω | x ∉ cluster (G ω) B ∧
      ∀ D ⊆ C, C.card ≤ 2*D.card → ∃ c ∈ D, ∃ u ∈ U c, u ∈ cluster (G ω) B} ≤
      (1-p^b)^((C.card+1)/2) := by
  let hit (D : Finset ι) (ω : E → Bool) (c : ι) :=
    ∃ u ∈ U c, u ∈ cluster (G (mask T D ω)) B
  refine hit_le (hit := hit) (success := {ω | x ∈ cluster (G ω) B})
    (full := fun ω c => ∃ u ∈ U c, u ∈ cluster (G ω) B) hp hd hb ?_ ?_ ?_
  · intro D ω τ h c _
    unfold hit
    rw [mask_eq h]
  · intro D hs ω hstop c hc hfull
    obtain ⟨u, hu, hr⟩ := hfull
    exact hstop c hc ⟨u, hu, cluster_subset_of_stop (hdrop D hs ω) hstop hr⟩
  · intro D hs ω c hc hh ho
    obtain ⟨u, hu, y, hy, hr⟩ := hh
    exact ⟨y, hy, (hr.mono (hm (mask_le T D ω))).trans (hconnect c (hs hc) ω ho u hu)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal
end
