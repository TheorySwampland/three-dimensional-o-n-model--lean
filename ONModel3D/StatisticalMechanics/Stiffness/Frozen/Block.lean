module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.GraphBox
import Mathlib.Tactic.Ring

/-! A source which stays away from the exterior although the exterior reaches
most boxes along its path is unlikely. Only boxes whose interior bonds are
all open with probability at least q are queried,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Scalar (cells Separated)

variable {Λ : Finset Site} {r k L : ℕ} {c x y : Site} {C : Finset Site}
  {A : Finset (Finset Site)}

/-- The bonds inside a translated box. -/
def inner (Λ : Finset Site) (r : ℕ) (c : Site) : Finset (Edge Λ) :=
  Finset.univ.filter fun e => ∃ b : ↥(incidentBonds Λ), e = .inl b ∧
    b.val.1 ∈ move c (box r) ∧ target b.val ∈ move c (box r)

theorem mem_inner {e : Edge Λ} : e ∈ inner Λ r c ↔ ∃ b : ↥(incidentBonds Λ), e = .inl b ∧
    b.val.1 ∈ move c (box r) ∧ target b.val ∈ move c (box r) := by
  simp only [inner, Finset.mem_filter, Finset.mem_univ, true_and]

theorem inner_card (Λ : Finset Site) (r : ℕ) (c : Site) :
    (inner Λ r c).card ≤ 3*(2*r+1)^3 := by
  refine le_trans ?_ (Scalar.Reveal.innerEdges_card (incidentBonds Λ) r c)
  refine le_trans (Finset.card_le_card (t := (Scalar.Reveal.innerEdges
    (incidentBonds Λ) r c).image Sum.inl) fun e he => ?_) Finset.card_image_le
  obtain ⟨b, rfl, hb⟩ := mem_inner.mp he
  exact Finset.mem_image_of_mem _ (Scalar.Reveal.mem_innerEdges.mpr hb)

theorem inner_disjoint (Λ : Finset Site) (h : Separated r C) :
    (C : Set Site).PairwiseDisjoint (inner Λ r) := by
  intro c hc d hd hcd
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  obtain ⟨b, rfl, hb, _⟩ := mem_inner.mp he
  obtain ⟨b', he', hb', _⟩ := mem_inner.mp hf
  obtain rfl := Sum.inl.inj he'
  exact Finset.disjoint_left.mp (h hc hd hcd) hb hb'

/-- Opening the interior bonds of a box joins all its points. -/
theorem inner_linked (hc : move c (box r) ⊆ Λ) {o ω : Edge Λ → Bool} (hω : ω ≤ o)
    (ho : ω ∈ Scalar.Reveal.opened (inner Λ r c)) {u v : Site} (hu : u ∈ move c (box r))
    (hv : v ∈ move c (box r)) :
    ((wiring Λ).graph o).Reachable (place Λ u) (place Λ v) := by
  refine reachable_place (Scalar.move_box_connected _ r c (fun u hu d hd => ?_) u hu v hv)
  have he : (u,d) ∈ incidentBonds Λ := mem_incident.mpr (.inl (hc hu))
  have h : ω (.inl ⟨(u,d),he⟩) = true := ho _ (mem_inner.mpr ⟨_, rfl, hu, hd⟩)
  have hh := hω (.inl ⟨(u,d),he⟩)
  rw [h] at hh
  exact Scalar.graph_mem_iff (e := (u,d)).mpr ⟨he, Bool.eq_true_of_true_le hh⟩

/-- In some family a quarter of the boxes avoid the component of the exterior. -/
def Avoided (Λ : Finset Site) (r k : ℕ) (A : Finset (Finset Site)) : Set (Edge Λ → Bool) :=
  {o | ∃ C ∈ A, ∃ S ⊆ C, k ≤ 4*S.card ∧ ∀ z ∈ cells r S, place Λ z ∉ (wiring Λ).component o}

theorem graph_union (Λ : Finset Site) (D F : Edge Λ → Bool) :
    Monotone fun ω => (wiring Λ).graph (union D F ω) := by
  intro ω τ h a b
  rintro ⟨hab, e, he, hs⟩
  refine ⟨hab, e, ?_, hs⟩
  have hh := h e
  revert he hh
  unfold union
  cases D e <;> cases F e <;> cases ω e <;> cases τ e <;> simp

theorem component_union (Λ : Finset Site) (D F ω : Edge Λ → Bool) :
    (wiring Λ).graph D ≤ (wiring Λ).graph (union D F ω) := by
  rintro a b ⟨hab, e, he, hs⟩
  exact ⟨hab, e, by simp [union, he], hs⟩

/-- The estimate for fixed binary edge sets. In every family at least one box
of every half has open interior with probability `q`. -/
theorem block_le {p : Edge Λ → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) {q : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Λ) (hy : y ∈ Λ) (hl : dist x y = (L:ℝ))
    (hgood : ∀ C ∈ A, C.card = k ∧ Separated r C)
    (hpath : ∀ P : Set Site, x ∈ P →
      (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ L → ∃ q ∈ P, dist p q = (a:ℝ)) →
      ∃ C ∈ A, ∀ c ∈ C, ∃ p ∈ P, p ∈ move c (box r))
    (hinside : ∀ C ∈ A, cells r C ⊆ Λ)
    (hopen : ∀ C ∈ A, ∀ B ⊆ C, k ≤ 2*B.card → ∃ c ∈ B, q ≤ ∏ e ∈ inner Λ r c, p e)
    {D : Edge Λ → Bool}
    (hD : Allowed (wiring Λ).term (spot (some ⟨x,hx⟩) + spot (some ⟨y,hy⟩)) D)
    (F : Edge Λ → Bool) :
    prob p {ω | union D F ω ∈ {o | some ⟨x,hx⟩ ∉ (wiring Λ).component o ∧ o ∉ Avoided Λ r k A}} ≤
      (1 - q)^(k/4) := by
  have hq0 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  rw [← place_in hx]
  by_cases hn : place Λ x ∈ (wiring Λ).component D
  · have he : {ω | union D F ω ∈ {o | place Λ x ∉ (wiring Λ).component o ∧
        o ∉ Avoided Λ r k A}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => h.1 (Wiring.mem_component.mpr
        ((Wiring.mem_component.mp hn).mono (component_union Λ D F ω)))
    rw [he]
    simpa only [prob, Set.indicator_empty, Pi.zero_apply, Finset.sum_const_zero] using
      pow_nonneg hq0 (k/4)
  have hr := (Wiring.source_reachable hD).resolve_left (by rwa [← place_in hx])
  rw [← place_in hx, ← place_in hy] at hr
  obtain ⟨hxP, hspread⟩ := lattice_spread hx hy hn hr hl
  obtain ⟨C, hC, hvisit⟩ := hpath _ hxP hspread
  obtain ⟨hsize, hsep⟩ := hgood C hC
  let C' := C.filter fun c => q ≤ ∏ e ∈ inner Λ r c, p e
  have hsub : C' ⊆ C := Finset.filter_subset _ _
  have hcard : k < 2*C'.card := by
    have h : C'.card + (C.filter fun c => ¬ q ≤ ∏ e ∈ inner Λ r c, p e).card = C.card :=
      Finset.card_filter_add_card_filter_not _
    by_contra hc
    obtain ⟨c, hc', hb⟩ := hopen C hC (C.filter fun c => ¬ q ≤ ∏ e ∈ inner Λ r c, p e)
      (Finset.filter_subset _ _) (by omega)
    exact (Finset.mem_filter.mp hc').2 hb
  have hmove (c) (hc : c ∈ C) : move c (box r) ⊆ Λ :=
    (Scalar.cell_subset hc).trans (hinside C hC)
  have h := graph_le (T := inner Λ r) (C := C') hp hq.2
    ((inner_disjoint Λ hsep).subset (Finset.coe_subset.mpr hsub))
    (fun c hc => (Finset.mem_filter.mp hc).2)
    (fun ω => (wiring Λ).graph (union D F ω)) {none}
    (fun c => {a | ∃ z ∈ move c (box r), a = place Λ z}) (place Λ x) (graph_union Λ D F)
    ?_ ?_
  · refine (prob_mono hp ?_).trans (h.trans
      (pow_le_pow_of_le_one hq0 (sub_le_self _ hq.1) (by omega)))
    rintro ω ⟨hω, hb⟩
    refine ⟨hω, fun D' hD' hm => ?_⟩
    by_contra hno
    refine hb ⟨C, hC, D', hD'.trans hsub, by omega, fun z hz hmem => hno ?_⟩
    obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz
    exact ⟨c, hc, _, ⟨z, hzc, rfl⟩, hmem⟩
  · rintro D' hD' ω a b ⟨hab, e, he, hs⟩
    by_cases hm : e ∈ D'.biUnion (inner Λ r)
    · obtain ⟨c, hc, hin⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨b', rfl, h₁, h₂⟩ := mem_inner.mp hin
      right
      exact ⟨c, hc, hs.elim (fun h => ⟨_, h₁, h.1⟩) (fun h => ⟨_, h₂, h.2⟩)⟩
    · left
      refine ⟨hab, e, ?_, hs⟩
      rw [union, Scalar.Reveal.mask, ite_eq_right hm]
      exact he
  · rintro c hc ω ho _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwc⟩ := hvisit c (hsub hc)
    refine (inner_linked (hmove c (hsub hc)) (fun e => ?_) ho hz hwc).trans ?_
    · unfold union
      cases D e <;> cases F e <;> cases ω e <;> simp
    · exact ((reachable_place hw).mono (component_union Λ D F ω)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
