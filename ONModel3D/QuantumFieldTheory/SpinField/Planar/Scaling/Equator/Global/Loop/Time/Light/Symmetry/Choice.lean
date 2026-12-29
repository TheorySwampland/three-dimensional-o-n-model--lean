module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Variance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Variance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Selecting one conditional vector with a large signal and simultaneous local approximation. -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open ContinuousLinearMap UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

private theorem average_norm_sq {T : VonNeumannAlgebra H} (p : Partition T) (Ω : H)
    {Y : Op} (hY : Y ∈ T.commutant) :
    ∑ i, ‖p.proj i Ω‖^2 * ‖Y (p.state Ω i)‖^2 = ‖Y Ω‖^2 := by
  rw [← projection_sum_norm_sq p.proj p.star p.orth p.sum (Y Ω)]
  apply Finset.sum_congr rfl
  intro i _
  have hcomm : p.proj i (Y Ω) = Y (p.proj i Ω) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hY _ (p.mem i)) Ω
  calc
    _ = ‖‖p.proj i Ω‖ • Y (p.state Ω i)‖^2 := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg (p.proj i Ω)), mul_pow]
    _ = _ := by rw [← Y.map_smul_of_tower, p.state_weight, hcomm]

/-- Pick a unit conditional vector with a large signal, controlled state error,
and simultaneous local coefficients for a finite table. -/
theorem choose_record (J : Type) [Fintype J] {δ ε L : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : H) (T P : VonNeumannAlgebra H),
      ‖Ω‖ = 1 → T ≤ T.commutant →
      (∀ p : Partition T, ∃ e : p.I → ℝ, (∀ i, 0 ≤ e i) ∧
        (∑ i, ‖p.proj i Ω‖^2 * e i) ≤ c ∧
        ∀ i, p.proj i Ω ≠ 0 → ∀ A ∈ P,
          ‖⟪p.state Ω i, A (p.state Ω i)⟫_ℂ - ⟪Ω, A Ω⟫_ℂ‖ ≤ e i * ‖A‖) →
      ∀ (A : J → VonNeumannAlgebra H) (X : J → Op),
        (∀ j, A j ≤ T.commutant) → (∀ j, X j ∈ join (A j) T) →
        ∀ Y ∈ T.commutant, ‖Y‖ ≤ L → 2 * δ ≤ ‖Y Ω‖^2 →
        ∃ ξ : H, ‖ξ‖ = 1 ∧ (∀ U ∈ T.commutant, U Ω = Ω → U ξ = ξ) ∧
          δ ≤ ‖Y ξ‖^2 ∧ (∀ Z ∈ P, ‖⟪ξ, Z ξ⟫_ℂ - ⟪Ω, Z Ω⟫_ℂ‖ ≤ ε * ‖Z‖) ∧
          ∀ j, ∃ B ∈ A j, ‖B‖ ≤ ‖X j‖ + 1 ∧ ‖X j ξ - B ξ‖ ≤ ε := by
  classical
  let η := min ε (ε ^ 2)
  have hη : 0 < η := lt_min hε (pow_pos hε _)
  let M := (L ^ 2 + 1) * (1 + (Fintype.card J : ℝ))
  have hM : 0 < M := by positivity
  let c := η * δ / (2 * M)
  have hc : 0 < c := div_pos (mul_pos hη hδ) (by positivity)
  have hsmall : M * c < η * δ := by
    calc
      _ = η * δ / 2 := by dsimp only [c]; field_simp
      _ < _ := half_lt_self (mul_pos hη hδ)
  refine ⟨c, hc, ?_⟩
  intro Ω T P hΩ ht he A X hA hX Y hY hYn hsignal
  let a := min c 1
  have ha : 0 < a := lt_min hc zero_lt_one
  have ha₂ : a ^ 2 ≤ c := calc
    _ = a * a := pow_two a
    _ ≤ a := mul_le_of_le_one_right ha.le (min_le_right _ _)
    _ ≤ c := min_le_left _ _
  obtain ⟨p, B, hB, happ⟩ := partition_select T ht A hA X hX Ω ha
  obtain ⟨e, he₀, he₁, he₂⟩ := he p
  let w (i : p.I) := ‖p.proj i Ω‖ ^ 2
  let d (i : p.I) := ‖Y (p.state Ω i)‖ ^ 2
  let f (j : J) (i : p.I) := ‖X j (p.state Ω i) - B j i (p.state Ω i)‖ ^ 2
  have hw : ∑ i, w i = 1 := by
    dsimp only [w]
    rw [projection_sum_norm_sq p.proj p.star p.orth p.sum Ω, hΩ, one_pow]
  have hd (i : p.I) : d i ≤ L ^ 2 := by
    have hi : ‖p.state Ω i‖ ≤ 1 := by
      by_cases h : p.proj i Ω = 0
      · simp [Partition.state, h]
      · exact (p.state_norm Ω h).le
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Y.le_of_opNorm_le hYn _).trans (mul_le_of_le_one_right hL hi)) 2
  have hf (j : J) : ∑ i, w i * f j i ≤ c := by
    dsimp only [w, f]
    rw [p.variance Ω ht (hA j) (hX j) (B j) (fun i => (hB j i).1)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (happ j) 2).trans ha₂
  have havg : 2 * δ ≤ ∑ i, w i * d i :=
    (average_norm_sq p Ω hY).symm ▸ hsignal
  obtain ⟨i, hi, hdi, hei, hfi⟩ := Partition.select_large w d e f
    (fun i => sq_nonneg _) hw hδ hη (sq_nonneg L) hd havg he₀
    (fun _ _ => sq_nonneg _) he₁ hf hsmall
  have hip : p.proj i Ω ≠ 0 := by
    intro hz
    simp [w, hz] at hi
  refine ⟨p.state Ω i, p.state_norm Ω hip, ?_, hdi, ?_, ?_⟩
  · intro U hU hUΩ
    have hcomm : p.proj i (U Ω) = U (p.proj i Ω) :=
      DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hU _ (p.mem i)) Ω
    rw [Partition.state, U.map_smul_of_tower, ← hcomm, hUΩ]
  · intro Z hZ
    exact (he₂ i hip Z hZ).trans
      (mul_le_mul_of_nonneg_right (hei.trans (min_le_left _ _)) (norm_nonneg Z))
  · intro j
    refine ⟨B j i, (hB j i).1, (hB j i).2, ?_⟩
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp ((hfi j).trans (min_le_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
