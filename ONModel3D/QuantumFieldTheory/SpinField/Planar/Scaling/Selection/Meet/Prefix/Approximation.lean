module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Center

/-! Test a local approximation against only the full prefix and
the current symbol. The unobserved future plays no role. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

namespace Reading

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {V : Reading T} {p : Law Ω} {ε : ℝ}

/-- A model for the new symbol given the local prior, tested against
a bounded function of the full prefix and that symbol only. It may be
a signed kernel, and need not preserve even the local marginal. -/
def Approximation (V : Reading T) (p : Law Ω) (ε : ℝ) : Prop :=
  ∀ i < T.length, ∃ k : V.Old i → V.New i → ℝ,
    ∀ b ≥ (0:ℝ), ∀ φ : T.Key i → V.New i → ℝ, (∀ y u, |φ y u| ≤ b) →
      |(∑ x, p.prob x * φ (T.key i x) (V.joint i x)) -
        ∑ x, p.prob x * ∑ u ∈ values (V.joint i), k (V.old i x) u * φ (T.key i x) u| ≤ b*ε

/-- The fresh model annihilates the centered test exactly, also for
rows of zero mass. The law-specific conditional kernel can therefore
replace the proposed model at a cost of at most a factor two. -/
theorem Approximation.separated (h : V.Approximation p ε) : V.Separated p (2*ε) := by
  intro i hi φ hφ
  obtain ⟨k,hk⟩ := h i hi
  let Δ (y : T.Key i) (u : V.New i) := φ y u - V.center p i φ y u
  have hd (y u) : |Δ y u| ≤ 2 := (abs_sub _ _).trans
    ((add_le_add (hφ _ _) (V.center_bound p i hφ y u)).trans (by norm_num))
  have hz : ∑ x, p.prob x * ∑ u ∈ values (V.joint i), k (V.old i x) u * Δ (T.key i x) u = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    simp only [Δ, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr (V.fixed p i φ u (fun y => k y u)).symm
  have he := hk 2 (by norm_num) Δ hd
  rw [hz, sub_zero] at he
  simp only [Δ, mul_sub, sum_sub_distrib, V.projection p i φ] at he
  exact he

/-- The one-law error may be given as an average of the local
conditional discrepancies. This uses no lower bound on full prefix
probabilities and no comparison between the two laws. -/
theorem of_mean (h : ∀ i < T.length, ∃ (K : Ω → V.New i → ℝ) (k : V.Old i → V.New i → ℝ),
    (∀ φ : T.Key i → V.New i → ℝ,
      ∑ x, p.prob x * φ (T.key i x) (V.joint i x) =
        ∑ x, p.prob x * ∑ u ∈ values (V.joint i), K x u * φ (T.key i x) u) ∧
    ∑ x, p.prob x * ∑ u ∈ values (V.joint i), |K x u - k (V.old i x) u| ≤ ε) :
    V.Approximation p ε := by
  intro i hi
  obtain ⟨K,k,he,hc⟩ := h i hi
  refine ⟨k,fun b hb φ hφ => ?_⟩
  rw [he, ← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hb)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg _), mul_left_comm b, ← sum_sub_distrib,
    mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun u _ => ?_)) (p.nonneg _)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ _ _) (abs_nonneg _)

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
