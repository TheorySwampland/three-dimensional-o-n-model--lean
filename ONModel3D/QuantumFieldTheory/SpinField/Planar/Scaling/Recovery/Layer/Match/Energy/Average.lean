module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Energy.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the diagonal of the calibration energy. Off the
diagonal a common wall estimate suffices. No independence between
the two spin components is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy

open MeasureTheory
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {π : ProbabilityMeasure Ω} {M E : ℝ}

def average (F : I → Ω → ℝ) (σ : Ω) := (∑ i, F i σ)/(Fintype.card I:ℝ)

def measure (G : I → Fin 2 → Ω → ℝ) (σ : Ω) :=
  (∑ i, ∑ j, G i j σ ^ 2)/(2*(Fintype.card I:ℝ))

theorem average_bound [Nonempty I] {F : I → Ω → ℝ}
    (hf : ∀ i, Continuous (F i)) (he : 0 ≤ E)
    (hd : ∀ i, (∫ σ, F i σ ^ 2 ∂π.toMeasure) ≤ M)
    (ho : ∀ i j, i ≠ j → (∫ σ, F i σ * F j σ ∂π.toMeasure) ≤ E) :
    (∫ σ, average F σ ^ 2 ∂π.toMeasure) ≤ E + M/(Fintype.card I:ℝ) := by
  classical
  have hp : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hi (i j : I) (_ : j ∈ Finset.univ) :
      Integrable (fun σ => F i σ * F j σ) π.toMeasure :=
    ((hf i).mul (hf j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh (i : I) (_ : i ∈ Finset.univ) :
      (∑ j, ∫ σ, F i σ * F j σ ∂π.toMeasure) ≤ (Fintype.card I:ℝ)*E + M := by
    refine le_trans (b := ∑ j, (E + if i = j then M else 0)) ?_ ?_
    · refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl]
        simp_rw [← sq]
        exact (hd i).trans (le_add_of_nonneg_left he)
      · simpa [h] using ho i j h
    · simp [Finset.sum_add_distrib]
  simp only [average,div_pow]
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i))]
  simp_rw [integral_finsetSum _ (hi _)]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hh) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem measure_sub [Nonempty I] (G : I → Fin 2 → Ω → ℝ) (σ : Ω) :
    measure G σ - 1 =
      (average (fun i τ => G i 0 τ ^ 2 - 1) σ +
        average (fun i τ => G i 1 τ ^ 2 - 1) σ)/2 := by
  have hp : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [measure,Fin.sum_univ_two,Finset.sum_add_distrib,average,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem measure_bound [Nonempty I] {G : I → Fin 2 → Ω → ℝ}
    (hg : ∀ i j, Continuous (G i j)) (he : 0 ≤ E)
    (hd : ∀ i j, (∫ σ, (G i j σ ^ 2 - 1)^2 ∂π.toMeasure) ≤ M)
    (ho : ∀ i i', i ≠ i' → ∀ j,
      (∫ σ, (G i j σ ^ 2 - 1) * (G i' j σ ^ 2 - 1) ∂π.toMeasure) ≤ E) :
    (∫ σ, (measure G σ - 1)^2 ∂π.toMeasure) ≤ E + M/(Fintype.card I:ℝ) := by
  let F (j : Fin 2) (i : I) (σ : Ω) := G i j σ ^ 2 - 1
  have hf (j : Fin 2) (i : I) : Continuous (F j i) :=
    ((hg i j).pow 2).sub continuous_const
  have hi (j : Fin 2) : Integrable (fun σ => average (F j) σ ^ 2) π.toMeasure :=
    (((continuous_finsetSum _ (fun i _ => hf j i)).div_const _).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hh (j : Fin 2) := average_bound (hf j) he (fun i => hd i j) (fun i k h => ho i k h j)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((hi 0).add (hi 1)).div_const 2) (ae_of_all _ fun σ => ?_)).trans ?_
  · rw [measure_sub]
    change ((average (F 0) σ + average (F 1) σ)/2)^2 ≤
      (average (F 0) σ ^ 2 + average (F 1) σ ^ 2)/2
    linarith only [sq_nonneg (average (F 0) σ - average (F 1) σ)]
  simp only [Pi.add_apply]
  rw [integral_div,integral_add (hi 0) (hi 1)]
  linarith only [hh 0,hh 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy
end
