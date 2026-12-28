module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Ring
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Restoration of the ordinary magnetic moment and every subword bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable {Ω : Type*} {I : Type} [DecidableEq I] {Y O : I → MeasurableSpace Ω}
    [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset I}
    {V Ψ : I → Ω → ℝ} {K B δ η : ℝ}

/-- The other sphere representatives can be exact or taken from the
observed markers. Only one error is estimated in each application of
Cauchy-Schwarz. -/
theorem compare_points (hB : 1 ≤ B) (hη : 0 ≤ η)
    (hv : ∀ i ∈ S, MemLp (V i) 2 μ)
    (he : ∀ i ∈ S, Second μ (V i - Ψ i) η)
    (hm : ∀ A ⊆ S, ∀ i ∈ S, i ∉ A → Second μ (rest S A i V Ψ) (B ^ (S.erase i).card)) :
    |(∫ x, word S V x ∂μ) - ∫ x, word S Ψ x ∂μ| ≤ S.card * (η * B ^ S.card) := by
  apply compare_word
  intro A ha i hi hi'
  obtain ⟨hr, hr'⟩ := hm A ha i hi hi'
  obtain ⟨hd, hd'⟩ := he i hi
  have hp : MemLp (Ψ i) 2 μ := by simpa only [sub_sub_cancel] using (hv i hi).sub hd
  have hsub := integral_sub ((hv i hi).integrable_mul hr) (hp.integrable_mul hr)
  simp only [Pi.mul_apply] at hsub
  rw [← hsub]
  simp_rw [← sub_mul]
  refine (abs_integral_mul_le_sqrt hd.integrable_sq hr.integrable_sq).trans ?_
  have h₁ := Real.sqrt_le_iff.mpr ⟨hη, hd'⟩
  have h₂ := Real.sqrt_le_iff.mpr ⟨pow_nonneg (zero_le_one.trans hB) _, hr'⟩
  exact mul_le_mul h₁ (h₂.trans (pow_le_pow_right₀ hB (card_le_card (erase_subset _ _))))
    (Real.sqrt_nonneg _) hη

variable [IsFiniteMeasure μ]

theorem Ring.recover (h : Ring μ Y O V K δ) (hB : 1 ≤ B) (hη : 0 ≤ η)
    (he : ∀ i ∈ S, Second μ (V i - Ψ i) η)
    (hm : ∀ A ⊆ S, ∀ i ∈ S, i ∉ A → Second μ (rest S A i V Ψ) (B ^ (S.erase i).card)) :
    |(∫ x, word S (predict μ Y V) x ∂μ) - ∫ x, word S Ψ x ∂μ| ≤
      S.card * (δ * K ^ S.card) + S.card * (η * B ^ S.card) := by
  have hv (i : I) (_ : i ∈ S) : MemLp (V i) 2 μ :=
    MemLp.of_bound (h.measured i).aestronglyMeasurable K (h.bound i)
  exact (abs_sub_le _ (∫ x, word S V x ∂μ) _).trans
    (add_le_add (h.first S) (compare_points hB hη hv he hm))

private theorem enlarge {n : ℕ} {u : ℝ} (hB : 1 ≤ B) (hu : n * u ≤ 1) :
    (B ^ n) ^ 2 + n * u ≤ ((2*B) ^ n) ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_pow, mul_pow]
    have hb : 1 ≤ (B ^ (n+1)) ^ 2 := one_le_pow₀ (one_le_pow₀ hB)
    have ht : (2:ℝ) ≤ 2 ^ (n+1) := le_self_pow₀ (by norm_num) (by omega)
    have hd : (2:ℝ) ≤ (2 ^ (n+1)) ^ 2 := ht.trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
    linarith only [hb, hu, mul_le_mul_of_nonneg_right hd (sq_nonneg (B ^ (n+1)))]

/-- A single bound on the ring error at the full word controls the
second moment of every zero-order subword, including the empty one. -/
theorem Ring.subword (h : Ring μ Y O V K δ) (hB : 1 ≤ B)
    (he : S.card * (δ * (K ^ S.card) ^ 2) ≤ 1)
    (hm : ∀ A ⊆ S, Second μ (word A V) (B ^ A.card)) :
    ∀ A ⊆ S, (∫ x, word A (predict μ Y V) x ^ 2 ∂μ) ≤ ((2*B) ^ A.card) ^ 2 := by
  intro A ha
  refine (h.second A).trans ((add_le_add_left (hm A ha).2 _).trans (enlarge hB ?_))
  have hk := h.lower
  have hδ := h.nonneg
  have hc := card_le_card ha
  apply le_trans _ he
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
