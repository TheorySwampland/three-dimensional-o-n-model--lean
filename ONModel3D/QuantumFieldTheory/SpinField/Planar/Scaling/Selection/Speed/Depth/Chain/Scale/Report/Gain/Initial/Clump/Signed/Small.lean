module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Signed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the polynomial cost of the checked logarithmic window. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Filter Reference Finset
open Recovery.Letter (Word)
open scoped Classical Topology

private theorem small_cost (a J : ℕ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ m : ℕ, 1 + (m : ℝ) ≤ M * (1 - Real.log d) ^ J →
      (2 / (Real.log 2 / 4) ^ 2) * (1 + (m : ℝ)) * ((1 + (m : ℝ)) ^ a * d) ^ 2 +
        3 * (C * d) / Real.sqrt d ≤ d ^ (3 / 8 : ℝ) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hz : Meet.PositiveScale l (fun d => d) :=
    ⟨self_mem_nhdsWithin, tendsto_id.mono_left nhdsWithin_le_nhds⟩
  let n := 2 * a + 1
  let K := 2 / (Real.log 2 / 4) ^ 2
  let E := K * M ^ n
  let D := E + 3 * C
  have hK : 0 ≤ K := div_nonneg zero_le_two (sq_nonneg _)
  have hE : 0 ≤ E := mul_nonneg hK (pow_nonneg hM _)
  have hD : 0 ≤ D := add_nonneg hE (mul_nonneg (by norm_num) hC)
  have ht : Tendsto (fun d : ℝ => d ^ (1 / 8 : ℝ)) l (𝓝 0) := by
    have h := hz.zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 8))
    rwa [Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] at h
  filter_upwards [hz.pos, hz.zero.eventually_le_const one_pos,
    window_mul_rpow hz (J * n) (show (0 : ℝ) < 1 by norm_num),
    ht.eventually_le_const (show 0 < (D + 1)⁻¹ by positivity)] with d hd hd₁ hwin hd₂ m hm
  let u := 1 + (m : ℝ)
  let L := 1 - Real.log d
  have hu : 0 ≤ u := by unfold u; positivity
  change (L ^ (J * n)) * d ^ (1 : ℝ) ≤ 1 at hwin
  rw [Real.rpow_one] at hwin
  have hp : u ^ n * d ≤ M ^ n := calc
    _ ≤ (M * L ^ J) ^ n * d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hm _) hd.le
    _ = M ^ n * (L ^ (J * n) * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hM _) hwin
  have hcharge : D * d ^ (1 / 8 : ℝ) ≤ 1 := calc
    _ ≤ D * (D + 1)⁻¹ := mul_le_mul_of_nonneg_left hd₂ hD
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < D + 1)).mpr (by linarith)
  have hsqrt : d ≤ Real.sqrt d := by
    apply (Real.le_sqrt hd.le hd.le).mpr
    simpa only [pow_two] using mul_le_of_le_one_right hd.le hd₁
  change K * u * (u ^ a * d) ^ 2 + 3 * (C * d) / Real.sqrt d ≤ d ^ (3 / 8 : ℝ)
  calc
    _ = K * (u ^ n * d) * d + (3 * C) * Real.sqrt d := by
      rw [show 3 * (C * d) / Real.sqrt d = (3 * C) * (d / Real.sqrt d) by ring, Real.div_sqrt]
      unfold n
      rw [show 2 * a + 1 = a * 2 + 1 by omega, pow_add, pow_one, pow_mul, mul_pow]
      ring
    _ ≤ E * d + (3 * C) * Real.sqrt d := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) hd.le) le_rfl
    _ ≤ D * Real.sqrt d := by
      unfold D
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsqrt hE) le_rfl
    _ = (D * d ^ (1 / 8 : ℝ)) * d ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hd]
      congr 2
      norm_num
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hd.le _) hcharge

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem signed_small (a J : ℕ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ δ > (0 : ℝ), ∀ {d : ℝ}, 0 < d → d ≤ δ → ∀ {p q : Letters A} {m : ℕ} {θ : ℝ},
      Real.log 2 ≤ θ → distance 2 a p q ≤ d → 1 + (m : ℝ) ≤ M * (1 - Real.log d) ^ J →
      ∀ T : Word A m → ℝ,
        (∑ x ∈ univ.filter (checked p q m), entries q (box m) x * |T x|) ≤ C * d →
      let V := cylinder (box m) (badWord p q m T θ (Real.sqrt d))
      p.toMeasure.real V + q.toMeasure.real V ≤ d ^ (3 / 8 : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (small_cost a J hC hM)
  refine ⟨δ, hδ, fun {d} hd hd' {p q m θ} hθ hdistance hm T hT => ?_⟩
  exact (bad_bound hdistance hθ (Real.sqrt_pos.2 hd) T hT).trans (h ⟨hd, hd'⟩ m hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
