module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Isolation
public import ONModel3D.StatisticalMechanics.FiniteDLR

/-! Disjoint translated neighborhoods for isolated marks, continuity/quenched.md,
lines 23–29 and 39–43. The exclusion set records all possible overlaps
of two copies of the same finite window, excluding the center itself. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

variable {T : Type} [AddCommGroup T] [DecidableEq T]

def exclusion (S : Finset T) (a : T) : Finset T :=
  ((S ×ˢ S).image (fun p => a + p.1 - p.2)).erase a

theorem notMem_exclusion (S : Finset T) (a : T) : a ∉ exclusion S a :=
  Finset.notMem_erase _ _

theorem card_exclusion_le (S : Finset T) (a : T) : (exclusion S a).card ≤ S.card ^ 2 := by
  refine Finset.card_erase_le.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, sq]

variable {S : Finset T} {ω : T → Option (Fin 3)} {a b : T}

theorem mem_exclusion_iff :
    b ∈ exclusion S a ↔ b ≠ a ∧ ∃ x ∈ S, ∃ y ∈ S, a + x = b + y := by
  rw [exclusion, Finset.mem_erase, Finset.mem_image]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨x,y⟩, h, he⟩
    exact ⟨x, (Finset.mem_product.mp h).1, y, (Finset.mem_product.mp h).2,
      sub_eq_iff_eq_add.mp he⟩
  · rintro ⟨x, hx, y, hy, he⟩
    exact ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, sub_eq_iff_eq_add.mpr he⟩

theorem Isolated.add_ne (ha : Isolated (exclusion S) ω a) (hb : Isolated (exclusion S) ω b)
    (hab : a ≠ b) (x : T) (hx : x ∈ S) (y : T) (hy : y ∈ S) : a + x ≠ b + y :=
  fun he => ha.not_mem hb (mem_exclusion_iff.mpr ⟨hab.symm, x, hx, y, hy, he⟩)

theorem Isolated.disjoint_image (ha : Isolated (exclusion S) ω a)
    (hb : Isolated (exclusion S) ω b) (hab : a ≠ b) :
    Disjoint (S.image (a + ·)) (S.image (b + ·)) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hz'
  exact ha.add_ne hb hab x hx y hy (he.trans he'.symm)

theorem card_exclusion_neighborhood_le (Λ : Finset Site) (π : Site →+ T) (a : T) :
    (exclusion ((neighborhood Λ).image π) a).card ≤ (neighborhood Λ).card ^ 2 :=
  (card_exclusion_le _ _).trans (Nat.pow_le_pow_left Finset.card_image_le _)

variable {Λ : Finset Site} {π : Site →+ T}

theorem Isolated.neighborhood_add_ne (ha : Isolated (exclusion ((neighborhood Λ).image π)) ω a)
    (hb : Isolated (exclusion ((neighborhood Λ).image π)) ω b) (hab : a ≠ b)
    (x : Site) (hx : x ∈ neighborhood Λ) (y : Site) (hy : y ∈ neighborhood Λ) :
    a + π x ≠ b + π y :=
  ha.add_ne hb hab _ (Finset.mem_image_of_mem π hx) _ (Finset.mem_image_of_mem π hy)

theorem Isolated.disjoint_neighborhood
    (ha : Isolated (exclusion ((neighborhood Λ).image π)) ω a)
    (hb : Isolated (exclusion ((neighborhood Λ).image π)) ω b) (hab : a ≠ b) :
    Disjoint ((neighborhood Λ).image (fun x => a + π x))
      ((neighborhood Λ).image (fun x => b + π x)) := by
  simpa only [Finset.image_image, Function.comp_def] using ha.disjoint_image hb hab

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
