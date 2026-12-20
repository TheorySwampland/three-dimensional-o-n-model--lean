module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BadRate
public import Mathlib.MeasureTheory.Measure.Real

/-! Union bound for a candidate family with at least half its boxes untouched,
continuity/scalar-variance/finite.md, lines 59–71. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory

def bad {Ω : Type*} (r k : ℕ) (A : Finset (Finset Site)) (K : Ω → Set Site) : Set Ω :=
  {ω | ∃ C ∈ A, ∃ S ⊆ C, k ≤ 2*S.card ∧ Disjoint (K ω) (cells r S : Set Site)}

theorem bad_eq_iUnion {Ω : Type*} (r k : ℕ) (A : Finset (Finset Site)) (K : Ω → Set Site) :
    bad r k A K = ⋃ C ∈ A, ⋃ S ∈ C.powerset.filter (fun S => k ≤ 2*S.card),
      {ω | Disjoint (K ω) (cells r S : Set Site)} := by
  ext ω
  simp only [bad, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
    exists_prop, and_assoc]

theorem measurableSet_bad {Ω : Type*} [MeasurableSpace Ω] (r k : ℕ) (A : Finset (Finset Site))
    {K : Ω → Set Site} (hK : ∀ x : Site, MeasurableSet {ω | x ∈ K ω}) :
    MeasurableSet (bad r k A K) := by
  rw [bad_eq_iUnion]
  refine Finset.measurableSet_biUnion _ fun C _ => Finset.measurableSet_biUnion _ fun S _ => ?_
  have he : {ω | Disjoint (K ω) (cells r S : Set Site)} =
      (⋃ x ∈ cells r S, {ω | x ∈ K ω})ᶜ := by
    ext ω
    simp [Set.disjoint_right]
  rw [he]
  exact (Finset.measurableSet_biUnion _ fun x _ => hK x).compl

theorem bad_union_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → Set Site)
    {r k : ℕ} {A : Finset (Finset Site)} {e : ℝ} (he : 0 ≤ e)
    (hcard : A.card ≤ spreadCount^k) (hsize : ∀ C ∈ A, C.card = k)
    (h : ∀ C ∈ A, ∀ S ⊆ C, k ≤ 2*S.card →
      μ.real {ω | Disjoint (K ω) (cells r S : Set Site)} ≤ e) :
    μ.real (bad r k A K) ≤ (2 * (spreadCount:ℝ))^k * e := by
  rw [bad_eq_iUnion]
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ((2:ℝ)^k * e) ?_).trans ?_)
  · intro C hC
    let B := C.powerset.filter (fun S => k ≤ 2*S.card)
    have hb : B.card ≤ 2^k := (Finset.card_filter_le _ _).trans_eq
      ((Finset.card_powerset C).trans (by rw [hsize C hC]))
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul B _ e ?_).trans ?_)
    · intro S hS
      obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hS
      exact h C hC S (Finset.mem_powerset.mp hs) hk
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) he
  · rw [nsmul_eq_mul, ← mul_assoc, mul_comm (A.card:ℝ), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)) he

theorem bad_le {c : ℝ} (hc : 0 < c) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (K : Ω → Set Site) {k : ℕ} {A : Finset (Finset Site)} {δ : ℝ}, 0 ≤ δ → 0 < k →
      A.card ≤ spreadCount^k →
      (∀ C ∈ A, C.card = k ∧ Separated r C ∧ ∀ S ⊆ C, ∀ u ∈ cells r S,
        (∑ v ∈ cells r S, (1 + dist u v)⁻¹) ≤ spreadEnergy * (r:ℝ)^2) →
      (∀ C ∈ A, ∀ S ⊆ C, k ≤ 2*S.card →
        let U := cells r S
        μ.real {ω | Disjoint (K ω) (U : Set Site)} ≤
          2 * Real.exp (-c * (U.card:ℝ)^2 / (∑ u ∈ U, ∑ v ∈ U, (1 + dist u v)⁻¹)) + δ) →
      μ.real (bad r k A K) ≤ 2 * Real.exp (-(k:ℝ)) + (2 * (spreadCount:ℝ))^k * δ := by
  obtain ⟨r₀, h₀, hr⟩ := bad_scale hc
  refine ⟨r₀, h₀, ?_⟩
  intro r hl Ω _ μ K k A δ hδ hk hcard hgood h
  refine (bad_union_le μ K (r := r) (e := 2 * Real.exp (-badRate * k) + δ)
    (by positivity) hcard (fun C hC => (hgood C hC).1) ?_).trans_eq ?_
  · intro C hC S hs hm
    obtain ⟨_, hsep, hrow⟩ := hgood C hC
    have hu := half_cells_le hsep hs hm
    have hb := bad_exponent_le hc (h₀.trans_le hl) (hr r hl) hk _ hu (hrow S hs)
    exact (h C hC S hs hm).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) zero_le_two) _)
  · rw [mul_add, mul_left_comm _ 2, badRate_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
