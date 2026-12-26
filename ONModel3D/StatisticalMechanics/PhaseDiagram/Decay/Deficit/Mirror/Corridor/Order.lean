module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor.Strip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch.Space

/-! The strip of each moving label separates that entire label from every other endpoint throughout the simultaneous shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor

open Finset

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Cumulant.Model (IsFace)
open Merge (Strip Region Offset shares)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n : Normal} {x : κ → Site} {r : ℕ} {f : κ → ι → Fin 3}

open Mirror.Insert (Rule)
open Sheet (Motion)
open Signed (Track)
open Touch (Choice)

variable {α : Type} [DecidableEq ι] [DecidableEq α]
  {R : Rule ι α} {M : Motion R} {hit : ι → Finset κ} {T : Track κ (Choice R)}
  {L U : ι → ℤ} {i : ι} {j k : κ}

/-- The same separation that supplies the cancellation gain supplies strips for
the tower as long as the terminal scale is sufficiently small. -/
structure Route (M : Motion R) (hit : ι → Finset κ) (T : Track κ (Choice R))
    (n : Normal) (L U : ι → ℤ) (r : ℕ) : Prop where
  link : Touch.Link M hit T
  space : Touch.Space M hit T n L U r
  face : IsFace n
  fixed : ∀ z, ∀ k ∉ T.H, T.x z k = T.x T.origin k
  cover : ∀ k ∈ T.H, ∃ i, k ∈ hit i
  small : ∀ i, 2*r ≤ M.gap i
  range : ∀ i, ∀ x ∈ R.nodes i, M.shift i x ∈ Table.Smooth.box (M.radius i)

/-- Before, inside, or after the interval of each retained label. -/
def code (T : Track κ (Choice R)) (hit : ι → Finset κ) (n : Normal) (L : ι → ℤ) (k : κ)
    (i : ι) : Fin 3 :=
  if k ∈ hit i then 1 else if n.ht (T.x T.origin k) < L i then 0 else 2

omit [Fintype κ] [DecidableEq α] in
theorem inside : code T hit n L k i = 1 ↔ k ∈ hit i := by
  unfold code
  by_cases h : k ∈ hit i
  · simp [h]
  · rw [ite_eq_right h]
    split <;> simp [h]

omit [Fintype κ] in
theorem Route.room (h : Route M hit T n L U r) (i : ι) :
    2 * M.radius i + r ≤ M.gap i := by
  have h₁ := h.space.size i
  have h₂ : 2654208 * M.radius i ≤ M.gap i := by unfold Source.gain at h₁; exact_mod_cast h₁
  have h₃ := h.small i
  omega

omit [Fintype κ] in
theorem Route.within (h : Route M hit T n L U r) (hk : k ∈ hit i) (z : Choice R) :
    L i - 2 * M.radius i ≤ n.ht (T.x z k) ∧ n.ht (T.x z k) ≤ U i + 2 * M.radius i := by
  have h₁ := h.space.contain i k hk
  have hv : T.x z k = T.x T.origin k + M.shift i (z.val i) := by
    rw [h.link.move z k (h.link.subset i hk),
      Touch.vector_eq (Touch.legs_disjoint h.link.disjoint) (show some k ∈ Touch.legs hit i from
        mem_map_of_mem _ hk)]
  have h₂ := Cumulant.Model.ht_ball n (show T.x z k ∈ Cumulant.ball (T.x T.origin k)
      (M.radius i) from fun c => by
    rw [hv, Pi.add_apply, add_sub_cancel_left]
    exact Cumulant.Model.mem_box.1 (h.range i _ (Fintype.mem_piFinset.1 z.property i)) c)
  omega

omit [Fintype κ] in
theorem Route.outside (h : Route M hit T n L U r) (hk : k ∉ hit i) :
    (∀ z, n.ht (T.x z k) ≤ L i - M.gap i) ∨ (∀ z, U i + M.gap i ≤ n.ht (T.x z k)) := by
  by_cases he : k ∈ T.H
  · obtain ⟨a,ha⟩ := h.cover k he
    have hr := h.room a
    rcases h.space.disjoint a i (fun e => hk (e ▸ ha)) with hd | hd
    · exact .inl fun z => by have := h.within ha z; omega
    · exact .inr fun z => by have := h.within ha z; omega
  · rcases h.space.apart T.origin i k hk with hd | hd
    · exact .inl fun z => by rw [h.fixed z k he]; omega
    · exact .inr fun z => by rw [h.fixed z k he]; omega

omit [Fintype κ] in
theorem Route.low (h : Route M hit T n L U r) (he : code T hit n L k i = 0) (z : Choice R) :
    n.ht (T.x z k) ≤ L i - M.gap i := by
  unfold code at he
  split at he
  · contradiction
  rcases h.outside ‹k ∉ hit i› with h' | h'
  · exact h' z
  split at he
  · have := h' T.origin
    have := h.space.interval i
    omega
  · contradiction

omit [Fintype κ] in
theorem Route.high (h : Route M hit T n L U r) (he : code T hit n L k i = 2) (z : Choice R) :
    U i + M.gap i ≤ n.ht (T.x z k) := by
  unfold code at he
  split at he
  · contradiction
  rcases h.outside ‹k ∉ hit i› with h' | h'
  · split at he
    · contradiction
    · have := h' T.origin
      have := h.space.pos i
      omega
  · exact h' z

omit [Fintype κ] in
theorem Route.ordered (h : Route M hit T n L U r) (z : Choice R) :
    Ordered (T.x z) n r (code T hit n L) := by
  intro i k j hkj
  have hr := h.room i
  have he : (code T hit n L k i = 0 ∧ code T hit n L j i = 1) ∨
      (code T hit n L k i = 0 ∧ code T hit n L j i = 2) ∨
      (code T hit n L k i = 1 ∧ code T hit n L j i = 2) := by omega
  rcases he with ⟨hk,hj⟩ | ⟨hk,hj⟩ | ⟨hk,hj⟩
  · have := h.low hk z
    have := h.within (inside.1 hj) z
    omega
  · have := h.low hk z
    have := h.high hj z
    have := h.space.interval i
    omega
  · have := h.within (inside.1 hk) z
    have := h.high hj z
    omega

omit [Fintype κ] in
theorem Route.common (h : Route M hit T n L U r)
    (he : code T hit n L k = code T hit n L j) :
    (k ∈ T.H ↔ j ∈ T.H) ∧ ∀ z, T.x z k - T.x z j = T.x T.origin k - T.x T.origin j := by
  have hh (l) : k ∈ hit l ↔ j ∈ hit l := by
    rw [← inside (T := T) (n := n) (L := L),he,inside]
  have ht : k ∈ T.H ↔ j ∈ T.H := by
    constructor
    · intro hk
      obtain ⟨l,hl⟩ := h.cover k hk
      exact h.link.subset l ((hh l).1 hl)
    · intro hj
      obtain ⟨l,hl⟩ := h.cover j hj
      exact h.link.subset l ((hh l).2 hl)
  refine ⟨ht, fun z => ?_⟩
  by_cases hk : k ∈ T.H
  · obtain ⟨l,hl⟩ := h.cover k hk
    have hd := Touch.legs_disjoint h.link.disjoint
    rw [h.link.move z k hk,h.link.move z j (ht.1 hk),
      Touch.vector_eq hd (show some k ∈ Touch.legs hit l from mem_map_of_mem _ hl),
      Touch.vector_eq hd (show some j ∈ Touch.legs hit l from mem_map_of_mem _ ((hh l).1 hl)),
      add_sub_add_right_eq_sub]
  · rw [h.fixed z k hk,h.fixed z j (mt ht.2 hk)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor
end
