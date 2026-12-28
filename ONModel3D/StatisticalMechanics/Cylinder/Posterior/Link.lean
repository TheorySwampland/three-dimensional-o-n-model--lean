module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Family

/-! Open all internal edges of separated boxes at a fixed positive price. -/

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

open Stiffness.Frozen (success tanh_mono extra tanh_nonneg)
variable [DecidableEq T]

def links (x : T) (p : Site →+ T) (r : ℕ) (c : Site) :=
  (((move c (box r)) ×ˢ Finset.univ).filter
    (fun e : LatticeBond => target e ∈ move c (box r))).image (edge x p)

theorem mem_links {e : Edge T} :
    e ∈ links x p r c ↔ ∃ b, e = edge x p b ∧
      b.1 ∈ move c (box r) ∧ target b ∈ move c (box r) := by
  simp only [links, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true, eq_comm (b := e)]
  exact exists_congr fun _ => and_comm

theorem links_card (x : T) (p : Site →+ T) (r : ℕ) (c : Site) :
    (links x p r c).card ≤ 3*(2*r+1)^3 := by
  refine Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq ?_)
  rw [Finset.card_product, move, Finset.card_map, Pressure.box_card,
    Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

theorem links_disjoint (x : T) (hs : Separated r C) (hi : Set.InjOn p (cells r C : Set Site)) :
    (C : Set Site).PairwiseDisjoint (links x p r) := by
  intro c hc d hd hcd
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨u,rfl,hu,_⟩ := mem_links.mp he
  obtain ⟨v,h, hv,_⟩ := mem_links.mp he'
  have heq : x + p u.1 = x + p v.1 := congrArg Prod.fst (Sum.inl.inj h)
  have huv := hi (Scalar.cell_subset hc hu) (Scalar.cell_subset hd hv) (add_left_cancel heq)
  exact Finset.disjoint_left.mp (hs hc hd hcd) hu (huv.symm ▸ hv)

theorem linked (hω : ω ≤ o) (ho : ω ∈ Scalar.Reveal.opened (links x p r c))
    (hu : u ∈ move c (box r)) (hv : v ∈ move c (box r)) :
    ((wire p).graph o).Reachable (some (place x p u)) (some (place x p v)) := by
  apply descend
  refine Scalar.move_box_connected _ r c (fun z hz d hd => ?_) u hu v hv
  have he : ω (edge x p (z,d)) = true :=
    ho _ (mem_links.mpr ⟨_,rfl,hz,hd⟩)
  have hl := hω (edge x p (z,d))
  rw [he] at hl
  exact Scalar.graph_mem_iff (e := (z,d)) |>.mpr (Bool.eq_true_of_true_le hl)

theorem product (hβ : 0 ≤ β) (hd : 0 ≤ δ) {a g : T → ℝ}
    (ha : ∀ z ∈ move c (box r), δ ≤ a (place x p z)) :
    success (β * (δ * δ)) r ≤ ∏ e ∈ links x p r c, extra (strength β p a g) e := by
  refine (pow_le_pow_of_le_one (sq_nonneg _) (Real.tanh_sq_lt_one _).le
    (links_card x p r c)).trans ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun e he => ?_
  obtain ⟨⟨z,i⟩, rfl, hz, ht⟩ := mem_links.mp he
  have hv := ha _ ht
  rw [target, place_step] at hv
  exact pow_le_pow_left₀ (tanh_nonneg (by positivity)) (tanh_mono
    (mul_le_mul_of_nonneg_left (mul_le_mul (ha z hz) hv hd (hd.trans (ha z hz))) hβ)) 2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
