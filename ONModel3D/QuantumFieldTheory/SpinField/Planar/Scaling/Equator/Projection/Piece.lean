module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Removal
import Mathlib.Tactic.Linarith

/-!
# Splitting one-leg windows into the three inversion regions

The two sign cuts are smooth because the original window vanishes on
a neighbourhood of the separating surface. No distributional derivative
of a characteristic function occurs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open UniqueCFT.Diamond (minkowski)
open UniqueCFT.Entropy.PulseWord.Algebra Filter Set
open scoped Topology ContDiff

variable {D F : Set (Point 2)} {f : RealTest}

namespace Band

private theorem positive_part (hf : Inside D f) {r : Point 2 → ℝ} (hr : Continuous r)
    (h : ∀ x ∈ tsupport ⇑f, r x ≠ 0) :
    ∃ g : RealTest, Inside D g ∧ tsupport ⇑g ⊆ tsupport ⇑f ∧
      (∀ x ∈ tsupport ⇑g, 0 < r x) ∧ ∀ x, g x = if 0 < r x then f x else 0 := by
  let u := fun x => if 0 < r x then f x else 0
  have hs : tsupport u ⊆ tsupport ⇑f ∩ {x | 0 ≤ r x} := by
    refine closure_minimal ?_ ((isClosed_tsupport ⇑f).inter (isClosed_le continuous_const hr))
    intro x hx
    change (if 0 < r x then f x else 0) ≠ 0 at hx
    split at hx
    · exact ⟨subset_tsupport ⇑f hx, le_of_lt (by assumption : 0 < r x)⟩
    · exact (hx rfl).elim
  have hc : HasCompactSupport u :=
    hf.1.isCompact.of_isClosed_subset (isClosed_tsupport u) (hs.trans inter_subset_left)
  have hd : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport ⇑f
    · rcases (h x hx).lt_or_gt with hh | hh
      · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [(hr.tendsto x).eventually_lt_const hh] with y hy
        exact ite_eq_right (not_lt.mpr (le_of_lt hy))
      · apply f.smooth'.contDiffAt.congr_of_eventuallyEq
        filter_upwards [(hr.tendsto x).eventually_const_lt hh] with y hy
        exact ite_eq_left hy
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [u, show f y = 0 from hy]
  have hu := hs.trans inter_subset_left
  exact ⟨hc.toSchwartzMap hd, ⟨hc, hu.trans hf.2⟩, hu,
    fun x hx => lt_of_le_of_ne (hs hx).2 (h x (hu hx)).symm, fun _ => rfl⟩

theorem separate (hf : Inside D f) {r : Point 2 → ℝ} (hr : Continuous r)
    (h : ∀ x ∈ tsupport ⇑f, r x ≠ 0) :
    ∃ u v : RealTest, Inside D u ∧ Inside D v ∧ tsupport ⇑u ⊆ tsupport ⇑f ∧
      tsupport ⇑v ⊆ tsupport ⇑f ∧ (∀ x ∈ tsupport ⇑u, r x < 0) ∧
      (∀ x ∈ tsupport ⇑v, 0 < r x) ∧ f = u + v := by
  obtain ⟨u, hu, hs, hn, he⟩ := positive_part hf hr.neg (fun x hx => neg_ne_zero.mpr (h x hx))
  obtain ⟨v, hv, ht, hp, he'⟩ := positive_part hf hr h
  refine ⟨u, v, hu, hv, hs, ht, fun x hx => neg_pos.mp (hn x hx), hp, ?_⟩
  refine SchwartzMap.ext fun x => ?_
  change f x = u x + v x
  rw [he, he']
  simp only [Pi.neg_apply, neg_pos]
  rcases lt_trichotomy (r x) 0 with h₀ | h₀ | h₀
  · rw [ite_eq_left h₀, ite_eq_right (not_lt.mpr h₀.le), add_zero]
  · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => h x hx h₀)
    simp [hz]
  · rw [ite_eq_right (not_lt.mpr h₀.le), ite_eq_left h₀, zero_add]

theorem triple (hf : Inside D f) (h : ∀ x ∈ tsupport ⇑f, minkowski x x ≠ 0) :
    ∃ s p m : RealTest, Inside D s ∧ Inside D p ∧ Inside D m ∧
      (∀ x ∈ tsupport ⇑s, minkowski x x < 0) ∧
      (∀ x ∈ tsupport ⇑p, 0 < minkowski x x ∧ 0 < x 0) ∧
      (∀ x ∈ tsupport ⇑m, 0 < minkowski x x ∧ x 0 < 0) ∧ f = s + (m + p) := by
  obtain ⟨s, t, hs, ht, _, _, ha, hb, he⟩ := separate hf
    (show Continuous (fun x => minkowski x x) by unfold minkowski; fun_prop) h
  have h₀ (x) (hx : x ∈ tsupport ⇑t) : x 0 ≠ 0 := by
    intro hh
    have h₁ := hb x hx
    unfold minkowski at h₁
    rw [hh] at h₁
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  obtain ⟨m, p, hm, hp, hmt, hpt, hn, hpos, he'⟩ :=
    separate ht (continuous_apply (0 : Fin 3)) h₀
  exact ⟨s, p, m, hs, hp, hm, ha, fun x hx => ⟨hb x (hpt hx), hpos x hx⟩,
    fun x hx => ⟨hb x (hmt hx), hn x hx⟩, he.trans (congrArg (s + ·) he')⟩

end Band

namespace Sector

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {K : Point 2 × Point 2 → ℝ}
    (S : Sector J D H) {Δ : ℝ} {θ : Conjugation E}

/-- Only genuine windows in the three open pieces occur in the
one-particle inversion formulas. -/
theorem inverts_of_pieces (hk : Band.Controls J D K)
    (hs : ∀ f, Inside D f → (∀ x ∈ tsupport ⇑f, minkowski x x < 0) →
      ∃ g, Inside (exterior D) g ∧ S.embed (polar S.space (S.vector f)) = leg J 0 g)
    (hp : ∀ f, Inside D f → (∀ x ∈ tsupport ⇑f, 0 < minkowski x x ∧ 0 < x 0) →
      ∃ g, Inside F g ∧ S.embed (polar S.space (S.vector f)) = phaseFactor Δ • leg J 0 g)
    (hm : ∀ f, Inside D f → (∀ x ∈ tsupport ⇑f, 0 < minkowski x x ∧ x 0 < 0) →
      ∃ g, Inside F g ∧ S.embed (polar S.space (S.vector f)) = θ.act (phaseFactor Δ • leg J 0 g)) :
    S.Inverts F Δ θ := by
  apply S.inverts_of_off hk
  intro f hf h
  obtain ⟨s, p, m, h₁, h₂, h₃, ha, hb, hc, he⟩ := Band.triple hf h
  have hvec : S.vector f = S.vector s + (S.vector m + S.vector p) := by
    apply S.embed.injective
    rw [map_add, map_add, S.apply f hf, S.apply s h₁, S.apply p h₂, S.apply m h₃, he]
    unfold leg field
    rw [map_add, map_add, map_add, map_add]
    rfl
  obtain ⟨a, hu, hsa⟩ := hs s h₁ ha
  obtain ⟨b, hv, hpb⟩ := hp p h₂ hb
  obtain ⟨c, hw, hmc⟩ := hm m h₃ hc
  rw [hvec, map_add, map_add, map_add, map_add, hsa, hpb, hmc]
  let P := Submodule.span ℝ (partners J D F Δ θ)
  refine subset_closure (P.add_mem (Submodule.subset_span ?_)
    (P.add_mem (Submodule.subset_span ?_) (Submodule.subset_span ?_)))
  · exact Or.inl (Or.inl ⟨a, hu, rfl⟩)
  · exact Or.inr ⟨c, hw, rfl⟩
  · exact Or.inl (Or.inr ⟨b, hv, rfl⟩)

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
