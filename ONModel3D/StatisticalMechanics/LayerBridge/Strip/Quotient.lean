module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR

/-! Transport of a supported angle gradient to an injective chart of
the periodic graph, os/vector/bridge.md, lines 40–44 and 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open PhaseDiagram

variable {T : Type} [AddCommGroup T] [DecidableEq T]

theorem torus_edge_mem (p : Site →+ T) (Λ : Finset Site) (e : T × Fin 3) :
    e ∈ (incidentBonds Λ).image (torusEdge p) ↔
      e.1 ∈ Λ.image p ∨ torusTarget p e ∈ Λ.image p := by
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rcases mem_incident.mp hd with hl | hr
    · exact .inl (Finset.mem_image_of_mem p hl)
    · exact .inr (Finset.mem_image.mpr ⟨target d, hr, by simp [target, torusTarget, torusEdge]⟩)
  · rintro (hl | hr)
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image.mpr ⟨(x, e.2), mem_incident.mpr (.inl hx), Prod.ext he rfl⟩
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hr
      refine Finset.mem_image.mpr ⟨(x - Pi.single e.2 1, e.2), mem_incident.mpr (.inr ?_), ?_⟩
      · simpa [target] using hx
      · exact Prod.ext (by simp [torusEdge, he, torusTarget]) rfl

theorem torus_edge_inside (p : Site →+ T) (Λ : Finset Site) (e : T × Fin 3)
    (he : e.1 ∈ Λ.image p ∨ torusTarget p e ∈ Λ.image p) :
    e.1 ∈ (neighborhood Λ).image p ∧ torusTarget p e ∈ (neighborhood Λ).image p := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ((torus_edge_mem p Λ e).mpr he)
  obtain ⟨hl, hr⟩ := endpoints_mem hd
  exact ⟨Finset.mem_image_of_mem p hl,
    Finset.mem_image.mpr ⟨target d, hr, by simp [target, torusTarget, torusEdge]⟩⟩

theorem lift_energy [Fintype T] {p : Site →+ T} {Λ : Finset Site}
    (hp : Set.InjOn p (neighborhood Λ : Set Site)) (f : Site → ℝ) (ho : ∀ x ∉ Λ, f x = 0) :
    ∃ g : T → ℝ, (∀ x ∈ neighborhood Λ, g (p x) = f x) ∧ (∀ t ∉ Λ.image p, g t = 0) ∧
      (∑ e : T × Fin 3, (g e.1 - g (torusTarget p e))^2) =
        ∑ e ∈ incidentBonds Λ, (f e.1 - f (target e))^2 := by
  let j := patchEmbedding p (neighborhood Λ) hp
  let F (x : ↥(neighborhood Λ)) := f x.val
  let g : T → ℝ := Function.extend j F 0
  have hi (x : Site) (hx : x ∈ neighborhood Λ) : g (p x) = f x :=
    j.injective.extend_apply F 0 ⟨x, hx⟩
  have hz (t : T) (ht : t ∉ Λ.image p) : g t = 0 := by
    by_cases he : ∃ x, j x = t
    · obtain ⟨x, rfl⟩ := he
      exact (hi x.val x.property).trans (ho x.val fun hx => ht (Finset.mem_image_of_mem p hx))
    · exact Function.extend_apply' F (0 : T → ℝ) t he
  refine ⟨g, hi, hz, ?_⟩
  let J := (incidentBonds Λ).image (torusEdge p)
  calc
    _ = ∑ e ∈ J, (g e.1 - g (torusTarget p e))^2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun e _ he => ?_
      have hn := not_or.mp (mt (torus_edge_mem p Λ e).mpr he)
      rw [hz _ hn.1, hz _ hn.2, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = _ := by
      unfold J
      rw [Finset.sum_image (torusEdge_injOn hp)]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hl, hr⟩ := endpoints_mem he
      rw [show torusTarget p (torusEdge p e) = p (target e) by simp [torusTarget, torusEdge, target],
        hi _ hr, show (torusEdge p e).1 = p e.1 from rfl, hi _ hl]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
