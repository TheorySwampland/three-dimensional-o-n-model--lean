module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish.Piece

/-! Expanding all terminal cumulants while retaining the common signed sum in each refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish

open Finset

open MeasureTheory

variable {ι : Type} [DecidableEq ι] {A B : Finset (Finset ι)} {D : Finset ι}

open Cumulant (cum)
variable {Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype 𝒰]
  {w : 𝒰 → ℝ} {G : 𝒰 → ι → Ω → ℝ} {d : ℕ} {X : ℝ}

def moment (μ : Measure Ω) (G : ι → Ω → ℝ) (C : Finset ι) : ℝ :=
  ∫ ω, ∏ i ∈ C, G i ω ∂μ

def mix (μ : Measure Ω) (w : 𝒰 → ℝ) (G : 𝒰 → ι → Ω → ℝ) (A B : Finset (Finset ι)) : ℝ :=
  ∑ u, w u * ((∏ C ∈ A, cum μ (G u) C) * ∏ C ∈ B, moment μ (G u) C)

def coefficient (π : Finpartition D) : ℝ :=
  (-1) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : ℝ)

theorem coefficient_le (π : Finpartition D) :
    |coefficient π| ≤ (#D:ℝ) ^ #D := by
  rw [coefficient, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  exact_mod_cast (Nat.factorial_le ((Nat.sub_le _ 1).trans π.card_parts_le_card)).trans
    (Nat.factorial_le_pow #D)

theorem mix_step (hd : D ∉ A) (he : Disjoint D (active B)) :
    mix μ w G (insert D A) B =
      ∑ π : Finpartition D, coefficient π * mix μ w G A (π.parts ∪ B) := by
  unfold mix
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_insert hd, cum, Tensor.cumulant, sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  have h : Disjoint π.parts B := (Pieces.parts π).disjoint_of_active (by rwa [active_parts])
  rw [prod_union h]
  change w u * (coefficient π * (∏ C ∈ π.parts, moment μ (G u) C) * _ * _) = _
  ring

theorem mix_le (hX : 0 ≤ X) (h : Pieces A) (h' : Pieces B)
    (hab : Disjoint (active A) (active B)) (hd : #(active A) ≤ d)
    (ht : ∀ T, Pieces T → active T = active A ∪ active B →
      |∑ u, w u * ∏ C ∈ T, moment μ (G u) C| ≤ X) :
    |mix μ w G A B| ≤ (d:ℝ) ^ (2 * #(active A)) * X := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    simpa [mix, active_empty] using ht B h' (by simp [active_empty])
  | insert D A hD ih =>
    have h₁ := h.fresh hD
    have hc := h.subset (subset_insert D A)
    rw [active_insert, disjoint_union_left] at hab
    rw [active_insert, card_union_of_disjoint h₁] at hd ⊢
    have h₂ (π : Finpartition D) :
        |mix μ w G A (π.parts ∪ B)| ≤ (d:ℝ) ^ (2 * #(active A)) * X := by
      refine ih hc ((Pieces.parts π).union h' (by rw [active_parts]; exact hab.1))
        ?_ (by omega) (fun T hT hA => ht T hT ?_)
      · rw [active_union, active_parts, disjoint_union_right, and_iff_right h₁.symm]; exact hab.2
      · rw [active_insert, hA, active_union, active_parts]
        ac_rfl
    rw [mix_step hD hab.1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h₃ : (Fintype.card (Finpartition D):ℝ) ≤ (d:ℝ)^#D :=
      (Table.Partition.card_partition_le D).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show #D ≤ d by omega)) _)
    have h₄ (π : Finpartition D) : |coefficient π| ≤ (d:ℝ)^#D :=
      (coefficient_le π).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show #D ≤ d by omega)) _)
    refine (sum_le_sum fun π _ => (abs_mul _ _).trans_le
      (mul_le_mul (h₄ π) (h₂ π) (abs_nonneg _) (by positivity))).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq ?_
    rw [mul_add, pow_add, two_mul #D, pow_add]
    ring

theorem expand (hX : 0 ≤ X) (h : Pieces A) (hd : #(active A) ≤ d)
    (ht : ∀ T, Pieces T → active T = active A →
      |∑ u, w u * ∏ C ∈ T, moment μ (G u) C| ≤ X) :
    |∑ u, w u * ∏ C ∈ A, cum μ (G u) C| ≤ (d:ℝ) ^ (2 * #(active A)) * X := by
  have he := mix_le (G := G) (w := w) (μ := μ) hX h Pieces.empty
    (by simp [active_empty]) hd (by simpa only [active_empty, union_empty] using ht)
  simpa only [mix, prod_empty, mul_one] using he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish
end
