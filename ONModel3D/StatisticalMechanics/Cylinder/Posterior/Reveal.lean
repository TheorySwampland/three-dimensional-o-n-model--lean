module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Link

/-! Reveal interior edges in boxes met before a winding path leaves the chart. Adapted from Frozen.block_le. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

variable {D F ω o : Edge T → Bool}

open Stiffness.Frozen (union prob prob_mono spot Allowed graph_le)
variable [Fintype T] [DecidableEq T]

def Avoided (x : T) (p : Site →+ T) (r k : ℕ) (A : Finset (Finset Site)) :
    Set (Edge T → Bool) :=
  {o | ∃ C ∈ A, ∃ S ⊆ C, k ≤ 4*S.card ∧
    ∀ z ∈ cells r S, some (place x p z) ∉ (wire p).component o}

omit [Fintype T] [DecidableEq T] in
theorem graph_union (p : Site →+ T) (D F : Edge T → Bool) :
    Monotone fun ω => (wire p).graph (union D F ω) := by
  intro ω τ h a b
  rintro ⟨hab, e, he, hs⟩
  refine ⟨hab, e, ?_, hs⟩
  have hh := h e
  revert he hh
  unfold union
  cases D e <;> cases F e <;> cases ω e <;> cases τ e <;> simp

omit [Fintype T] [DecidableEq T] in
theorem component_union (p : Site →+ T) (D F ω : Edge T → Bool) :
    (wire p).graph D ≤ (wire p).graph (union D F ω) := by
  rintro a b ⟨hab, e, he, hs⟩
  exact ⟨hab, e, by simp [union, he], hs⟩

theorem Family.reveal (hf : Family r R k A)
    (hi : Set.InjOn p (box (3*R) : Set Site)) (hy : Far x y p R)
    {b : Edge T → ℝ} (hb : ∀ e, b e ∈ Set.Icc (0:ℝ) 1) {q : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hopen : ∀ C ∈ A, ∀ B ⊆ C, k ≤ 2*B.card → ∃ c ∈ B, q ≤ ∏ e ∈ links x p r c, b e)
    (hD : Allowed (wire p).term (spot (some x) + spot (some y)) D)
    (F : Edge T → Bool) :
    prob b {ω | union D F ω ∈ {o | some x ∉ (wire p).component o ∧
      o ∉ Avoided x p r k A}} ≤ (1 - q)^(k/4) := by
  have hq0 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  by_cases hn : some x ∈ (wire p).component D
  · have he : {ω | union D F ω ∈ {o | some x ∉ (wire p).component o ∧
        o ∉ Avoided x p r k A}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => h.1 (Wiring.mem_component.mpr
        ((Wiring.mem_component.mp hn).mono (component_union p D F ω)))
    rw [he]
    simpa only [prob, Set.indicator_empty, Pi.zero_apply, Finset.sum_const_zero] using
      pow_nonneg hq0 (k/4)
  have hr := (Wiring.source_reachable hD).resolve_left hn
  obtain ⟨C,hC,hvisit⟩ := hf.witness hy hn hr
  obtain ⟨hsize,hsep,_⟩ := hf.good C hC
  let C' := C.filter fun c => q ≤ ∏ e ∈ links x p r c, b e
  have hsub : C' ⊆ C := Finset.filter_subset _ _
  have hcard : k < 2*C'.card := by
    have h : C'.card + (C.filter fun c => ¬ q ≤ ∏ e ∈ links x p r c, b e).card = C.card :=
      Finset.card_filter_add_card_filter_not _
    by_contra hc
    obtain ⟨c, hc', hb⟩ := hopen C hC (C.filter fun c => ¬ q ≤ ∏ e ∈ links x p r c, b e)
      (Finset.filter_subset _ _) (by omega)
    exact (Finset.mem_filter.mp hc').2 hb
  have h := graph_le (T := links x p r) (C := C') hb hq.2
    ((links_disjoint x hsep (hi.mono (hf.inside C hC))).subset (Finset.coe_subset.mpr hsub))
    (fun c hc => (Finset.mem_filter.mp hc).2)
    (fun ω => (wire p).graph (union D F ω)) {none}
    (fun c => {a | ∃ z ∈ move c (box r), a = some (place x p z)}) (some x) (graph_union p D F)
    ?_ ?_
  · refine (prob_mono hb ?_).trans (h.trans
      (pow_le_pow_of_le_one hq0 (sub_le_self _ hq.1) (by omega)))
    rintro ω ⟨hω, hb⟩
    refine ⟨hω, fun D' hD' hm => ?_⟩
    by_contra hno
    refine hb ⟨C, hC, D', hD'.trans hsub, by omega, fun z hz hmem => hno ?_⟩
    obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz
    exact ⟨c, hc, _, ⟨z, hzc, rfl⟩, hmem⟩
  · rintro D' hD' ω a b ⟨hab, e, he, hs⟩
    by_cases hm : e ∈ D'.biUnion (links x p r)
    · obtain ⟨c, hc, hin⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨b', rfl, h₁, h₂⟩ := mem_links.mp hin
      rw [fst_edge, snd_edge] at hs
      right
      exact ⟨c, hc, hs.elim (fun h => ⟨_, h₁, h.1⟩) (fun h => ⟨_, h₂, h.2⟩)⟩
    · left
      refine ⟨hab, e, ?_, hs⟩
      rw [union, Scalar.Reveal.mask, ite_eq_right hm]
      exact he
  · rintro c hc ω ho _ ⟨z, hz, rfl⟩
    obtain ⟨w, hwc, hw⟩ := hvisit c (hsub hc)
    refine (linked (o := union D F ω) (fun e => ?_) ho hz hwc).trans ?_
    · unfold union
      cases D e <;> cases F e <;> cases ω e <;> simp
    · exact (hw.mono (component_union p D F ω)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
