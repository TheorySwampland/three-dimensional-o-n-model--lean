module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Sequence

/-!
# Physical scale of a normalized insertion

The prediction degree is tested at fixed fractions of the inverse mesh.
The floor in the observation radius is retained before taking the limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

variable {c : Part} {ε : ℝ}

/-- A sequence of local insertions in a fixed cubic type. The uniform
norm at a single mesh is allowed to grow along the sequence. -/
structure Local (c : Part) (n : ℕ → ℕ) where
  X : ℕ → Observable
  r : ℕ → ℕ
  admissible : ∀ j, Admissible c (X j)
  support : ∀ j, DependsOn (X j) (box (r j) : Set Site)
  shrinks : ∀ K : ℕ, ∀ᶠ j in atTop, K * r j ≤ n j

namespace Local

variable {n : ℕ → ℕ} {p : ℝ}

/-- A common power law for the predictions at all fixed subunit radii. -/
def Degree (Z : Local c n) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u < 1 → ∀ᶠ j in atTop,
    prediction (Z.X j) ⌊u * n j⌋₊ ≤ C * u ^ (-p)

theorem Degree.bounded {Z : Local c n} (h : Z.Degree p) {u : ℝ} (hu : 0 < u)
    (hu' : u < 1) :
    ∃ C : ℝ, ∀ᶠ j in atTop, prediction (Z.X j) ⌊u * n j⌋₊ ≤ C := by
  obtain ⟨C, _, hh⟩ := h
  exact ⟨_, hh u hu hu'⟩

/-- Reindexing at a cofinal sequence preserves the local data. -/
def along (Z : Local c n) {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) : Local c (n ∘ φ) where
  X := Z.X ∘ φ
  r := Z.r ∘ φ
  admissible j := Z.admissible (φ j)
  support j := Z.support (φ j)
  shrinks K := h.eventually (Z.shrinks K)

theorem Degree.along {Z : Local c n} (h : Z.Degree p) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : (Z.along hφ).Degree p := by
  obtain ⟨C, hC, hh⟩ := h
  exact ⟨C, hC, fun u hu hu' => hφ.eventually (hh u hu hu')⟩

theorem Degree.mono {Z : Local c n} (h : Z.Degree p) {p' : ℝ} (hp : p ≤ p') :
    Z.Degree p' := by
  obtain ⟨C, hC, hh⟩ := h
  refine ⟨C, hC, fun u hu hu' => ?_⟩
  filter_upwards [hh u hu hu'] with j hj
  exact hj.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hu hu'.le (neg_le_neg hp)) hC.le)

theorem bounded (Z : Local c n) (j : ℕ) : IsBoundedObservable (Z.X j) :=
  .of_admissible (Z.admissible j)

end Local

namespace Sample

/-- Pass from the unit envelope to an observable in physical units. -/
def insertion (q : Sample c ε) : Observable := ((q.n : ℝ) ^ 3) • q.X

theorem insertion_prediction (q : Sample c ε) (k : ℕ) :
    prediction q.insertion k = (q.n : ℝ) ^ 3 * prediction q.X k := by
  rw [insertion, prediction_smul, abs_of_nonneg (by positivity)]

theorem insertion_bound (q : Sample c ε) {i : ℕ} (hr : q.r ≤ i) (hi : i ≤ q.n) :
    prediction q.insertion i ≤ ((i : ℝ) / q.n) ^ (-(3 + ε)) := by
  have hn : 0 < (q.n : ℝ) := by exact_mod_cast q.n_pos
  have hp : 0 < (i : ℝ) := by exact_mod_cast q.pos.trans_le hr
  have hu : 0 < (i : ℝ) / q.n := div_pos hp hn
  rw [Real.rpow_neg hu.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hu _),
    Real.rpow_add hu, insertion_prediction]
  norm_num
  apply le_trans _ (q.envelope.bound i hr hi)
  apply le_of_eq
  field_simp

end Sample

namespace Shrinks

variable {q : ℕ → Sample c ε}

/-- A vanishing-support sequence in the original reciprocal integer mesh. -/
def insertion (h : Shrinks q) : Local c (fun j => (q j).n) where
  X j := (q j).insertion
  r j := (q j).r
  admissible j := (q j).admissible.smul _
  support j := support_smul (q j).support _
  shrinks := h

theorem insertion_bound (h : Shrinks q) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, prediction (q j).insertion ⌊u * (q j).n⌋₊ ≤ u ^ (-(3 + ε)) + d := by
  have ht : Tendsto (fun j => (⌊u * (q j).n⌋₊ : ℝ) / (q j).n) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp
      (tendsto_natCast_atTop_atTop.comp h.grows)
  have hw := (ht.rpow_const (p := -(3 + ε)) (.inl hu.ne')).eventually_le_const
    (lt_add_of_pos_right _ hd)
  filter_upwards [h.size_zero.eventually_lt_const hu, hw] with j hj hbound
  have hm := (div_lt_iff₀ (by exact_mod_cast (q j).n_pos : 0 < ((q j).n : ℝ))).mp hj
  have hl : ⌊u * (q j).n⌋₊ ≤ (q j).n := by
    exact (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) hu')).trans_eq (Nat.floor_natCast _)
  exact ((q j).insertion_bound (Nat.le_floor hm.le) hl).trans hbound

theorem degree (h : Shrinks q) : h.insertion.Degree (3 + ε) := by
  refine ⟨2, by norm_num, fun u hu hu' => ?_⟩
  simpa only [two_mul, insertion] using
    h.insertion_bound hu hu'.le (Real.rpow_pos_of_pos hu (-(3 + ε)))

end Shrinks

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
