module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Range

/-! Uniform separation and bounds for the doubled tuples in each reflection square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {m : ℕ} {a : Spacing} {δ C ρ : ℝ} {n : Normal}
  {x : Fin m → Site} {S : Finset (Fin m)} {d p : ℤ}

private theorem dist_eq (a : Spacing) (u v : Site) :
    dist (position a u) (position a v) = a.val * dist u v :=
  dist_sample_site a u v

private theorem height_bound (a : Spacing) (n : Normal) (u : Site) :
    |(n.ht u : ℝ) * a.val| ≤ 2 * ‖position a u‖ := by
  have h : ‖position a u‖ = a.val * ‖u‖ := norm_sample_site a u
  rw [h, abs_mul, abs_of_pos a.property]
  have he := mul_le_mul_of_nonneg_right (n.bound u) a.property.le
  rw [dist_zero_right] at he
  linarith

private theorem mirror_bound {u : Site} (hC : ‖position a u‖ ≤ C)
    (hd : |(d : ℝ) * a.val| ≤ 2 * C + δ) :
    ‖position a (n.mirror d u)‖ ≤ 3 * C + δ := by
  have h : ‖position a u‖ = a.val * ‖u‖ := norm_sample_site a _
  rw [h] at hC
  have he : ‖position a (n.mirror d u)‖ =
      a.val * dist (n.mirror d u) 0 := by
    rw [dist_zero_right]
    exact norm_sample_site a _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (dist_triangle _ (n.mirror d 0) _) a.property.le).trans ?_
  rw [(n.mirror_isometry d).dist_eq, dist_zero_right, dist_comm, n.dist_mirror,
    map_zero, Int.cast_zero, sub_zero]
  rw [abs_mul, abs_of_pos a.property] at hd
  linarith

theorem Levels.bounds (h : Levels a δ n x S d p) (hδ : 0 < δ) (hC : 0 ≤ C)
    (he : Enclosed C ρ (position a ∘ x)) :
    |(d : ℝ) * a.val| ≤ 2 * C + δ ∧
      |((d - 2 * p : ℤ) : ℝ) * a.val| ≤ 2 * C + δ := by
  have hb (i : Fin m) : |(n.ht (x i) : ℝ) * a.val| ≤ 2 * C :=
    (height_bound a n _).trans (mul_le_mul_of_nonneg_left (he.1 i) (by norm_num))
  have hl := h.lower
  have hu := h.upper
  rw [abs_le, abs_le]
  rcases h.anchor with hz | ⟨i, heq⟩
  · rw [hz]
    push_cast
    constructor <;> constructor <;> linarith
  have ha := abs_le.mp (hb i)
  rcases heq with h' | h' <;> rw [h'] <;> push_cast <;>
    constructor <;> constructor <;> linarith

private theorem mirror_gap {u v : Site}
    (hh : d + 2 * p ≤ n.ht u ∧ d + 2 * p ≤ n.ht v ∨
      n.ht u ≤ d - 2 * p ∧ n.ht v ≤ d - 2 * p)
    (hl : δ / 16 ≤ (p : ℝ) * a.val) :
    δ / 8 ≤ dist (position a u) (position a (n.mirror d v)) := by
  rw [dist_eq]
  have hb := n.bound (u - n.mirror d v)
  rw [map_sub, n.ht_mirror, dist_zero_right, ← dist_eq_norm, abs_le] at hb
  have h : 4 * (p : ℝ) ≤ 2 * dist u (n.mirror d v) := by
    rcases hh with hh | hh
    · refine le_trans ?_ hb.2
      exact_mod_cast (show 4 * p ≤ n.ht u - (2 * d - n.ht v) by omega)
    · refine le_trans ?_ (neg_le.mp hb.1)
      exact_mod_cast (show 4 * p ≤ -(n.ht u - (2 * d - n.ht v)) by omega)
  linarith [mul_le_mul_of_nonneg_left h a.property.le]

/-- The original positions and their mirror images, indexed by two copies
of the chosen group. -/
def doubled (n : Normal) (d : ℤ) (x : Fin m → Site) (S : Finset (Fin m)) :
    S ⊕ S → Site :=
  Sum.elim (fun i => x i) (fun i => n.mirror d (x i))

theorem enclosed_doubled (hδ : 0 < δ) (hC : 0 ≤ C) (he : Enclosed C ρ (position a ∘ x))
    (hd : |(d : ℝ) * a.val| ≤ 2 * C + δ) (hl : δ / 16 ≤ (p : ℝ) * a.val)
    (hs : (∀ i ∈ S, d + 2 * p ≤ n.ht (x i)) ∨ (∀ i ∈ S, n.ht (x i) ≤ d - 2 * p)) :
    Enclosed (3 * C + δ) (min ρ (δ / 8)) (position a ∘ doubled n d x S) := by
  have cross (i j : S) : δ / 8 ≤ dist (position a (x i)) (position a (n.mirror d (x j))) := by
    apply mirror_gap (p := p) _ hl
    exact hs.imp (fun h => ⟨h _ i.property, h _ j.property⟩)
      (fun h => ⟨h _ i.property, h _ j.property⟩)
  constructor
  · rintro (i | i)
    · exact (he.1 i).trans (by linarith)
    · exact mirror_bound (n := n) (he.1 i) hd
  · rintro (i | i) (j | j) hij
    · exact (min_le_left _ _).trans (he.2 i j fun h =>
        hij (congrArg Sum.inl (Subtype.ext h)))
    · exact (min_le_right _ _).trans (cross i j)
    · rw [dist_comm]
      exact (min_le_right _ _).trans (cross j i)
    · have h := he.2 i j fun h => hij (congrArg Sum.inr (Subtype.ext h))
      change ρ ≤ dist (position a (x i)) (position a (x j)) at h
      change _ ≤ dist (position a (n.mirror d (x i))) (position a (n.mirror d (x j)))
      rw [dist_eq, (n.mirror_isometry d).dist_eq, ← dist_eq]
      exact (min_le_left _ _).trans h

theorem Levels.enclosed (h : Levels a δ n x S d p) (hδ : 0 < δ) (hC : 0 ≤ C)
    (he : Enclosed C ρ (position a ∘ x)) :
    Enclosed (3 * C + δ) (min ρ (δ / 8)) (position a ∘ doubled n d x S) ∧
      Enclosed (3 * C + δ) (min ρ (δ / 8)) (position a ∘ doubled n (d - 2 * p) x Sᶜ) := by
  obtain ⟨ha, hb⟩ := h.bounds hδ hC he
  refine ⟨enclosed_doubled hδ hC he ha h.lower (.inl h.high),
    enclosed_doubled hδ hC he hb h.lower (.inr ?_)⟩
  intro i hi
  have := h.low i (Finset.mem_compl.mp hi)
  omega

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
