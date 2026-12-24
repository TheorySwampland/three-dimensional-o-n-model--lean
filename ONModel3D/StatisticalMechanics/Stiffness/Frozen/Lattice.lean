module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Cluster
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Reveal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.OddPath
import Mathlib.Tactic.Linarith

/-! The Ising model of a finite lattice region with positive exterior signs,
arbitrary bond strengths and site fields, as a graph with one exterior point.
Open lattice paths inside the region are paths of this graph,
continuity/scalar-variance/field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Λ : Finset Site} {o : ↥(incidentBonds Λ) ⊕ ↥Λ → Bool} {x y z w : Site}

/-- The bonds touching a region and the fields inside it. -/
abbrev Edge (Λ : Finset Site) : Type := ↥(incidentBonds Λ) ⊕ ↥Λ

/-- A lattice site as a point of the graph. -/
def place (Λ : Finset Site) (x : Site) : Option ↥Λ := if h : x ∈ Λ then some ⟨x,h⟩ else none

theorem place_in (h : x ∈ Λ) : place Λ x = some ⟨x,h⟩ := dite_eq_left h

theorem place_out (h : x ∉ Λ) : place Λ x = none := dite_eq_right h

/-- Bonds join lattice sites and every field joins its site to the exterior. -/
def wiring (Λ : Finset Site) : Wiring ↥Λ (Edge Λ) where
  fst := Sum.elim (fun e => place Λ e.val.1) some
  snd := Sum.elim (fun e => place Λ (target e.val)) fun _ => none

/-- The strengths of the bonds and of the fields. -/
def strength (J : LatticeBond → ℝ) (g : Site → ℝ) : Edge Λ → ℝ :=
  Sum.elim (fun e => J e.val) fun x => g x.val

theorem strength_nonneg {J : LatticeBond → ℝ} {g : Site → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hg : ∀ x, 0 ≤ g x) (e : Edge Λ) : 0 ≤ strength J g e := by
  cases e
  · exact hJ _
  · exact hg _

/-- The open lattice bonds. -/
def bondSet (o : Edge Λ → Bool) : Set LatticeBond :=
  {e | ∃ h : e ∈ incidentBonds Λ, o (.inl ⟨e,h⟩) = true}

theorem reachable_place (h : (Scalar.graph (bondSet o)).Reachable x y) :
    ((wiring Λ).graph o).Reachable (place Λ x) (place Λ y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | @tail u v _ huv ih =>
    obtain ⟨e, ⟨he, ho⟩, hab⟩ := Scalar.graph_adj.mp huv
    have hr := (wiring Λ).ends_reachable (e := .inl ⟨e,he⟩) ho
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans hr
    · exact ih.trans hr.symm

/-- Away from the exterior every path of the graph is a lattice path. -/
theorem reachable_site (hx : x ∈ Λ) (hn : place Λ x ∉ (wiring Λ).component o)
    {a : Option ↥Λ} (h : ((wiring Λ).graph o).Reachable (place Λ x) a) :
    ∃ z ∈ Λ, a = place Λ z ∧ (Scalar.graph (bondSet o)).Reachable x z := by
  have h' := h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h'
  induction h' with
  | refl => exact ⟨x, hx, rfl, .rfl⟩
  | @tail u v hu huv ih =>
    have hu' := (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hu
    obtain ⟨z, hz, rfl, hr⟩ := ih hu'
    have hnone (b : Option ↥Λ) (hb : ((wiring Λ).graph o).Reachable (place Λ x) b) :
        b ≠ none := fun he => hn (Wiring.mem_component.mpr (he ▸ hb).symm)
    have hv := hnone v h
    obtain ⟨_, e, ho, hab⟩ := huv
    have hinj {s t : Site} (hs : s ∈ Λ) (he : place Λ s = place Λ t) : s = t := by
      by_cases ht : t ∈ Λ
      · rw [place_in hs, place_in ht] at he
        exact congrArg Subtype.val (Option.some.inj he)
      · rw [place_in hs, place_out ht] at he
        exact (Option.some_ne_none _ he).elim
    have hmem {t : Site} (ht : place Λ t ≠ none) : t ∈ Λ := by
      by_contra hc
      exact ht (place_out hc)
    cases e with
    | inr s =>
      rcases hab with ⟨_, he⟩ | ⟨_, he⟩
      · exact (hv he).elim
      · exact (hnone _ hu' he).elim
    | inl e =>
      have hadj : (Scalar.graph (bondSet o)).Adj e.val.1 (target e.val) :=
        Scalar.graph_mem_iff.mpr ⟨e.property, ho⟩
      rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine ⟨target e.val, hmem fun hc => hv (h₂.trans hc), h₂, ?_⟩
        have hs : z = e.val.1 := hinj hz h₁
        rw [hs] at hr
        exact hr.trans hadj.reachable
      · refine ⟨e.val.1, hmem fun hc => hv (h₁.trans hc), h₁, ?_⟩
        have hs : z = target e.val := hinj hz h₂
        rw [hs] at hr
        exact hr.trans hadj.symm.reachable

/-- The lattice component of a point away from the exterior meets every
intermediate distance. -/
theorem lattice_spread (hx : x ∈ Λ) (hy : y ∈ Λ) (hn : place Λ x ∉ (wiring Λ).component o)
    (h : ((wiring Λ).graph o).Reachable (place Λ x) (place Λ y)) {L : ℕ}
    (hl : dist x y = (L:ℝ)) :
    let P := {z | (Scalar.graph (bondSet o)).Reachable x z}
    x ∈ P ∧ ∀ p ∈ P, ∀ a : ℕ, 2*a ≤ L → ∃ q ∈ P, dist p q = (a:ℝ) := by
  obtain ⟨z, hz, he, hr⟩ := reachable_site hx hn h
  rw [place_in hy, place_in hz] at he
  obtain rfl : y = z := congrArg Subtype.val (Option.some.inj he)
  exact ⟨SimpleGraph.Reachable.rfl, Scalar.component_spread hr hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
