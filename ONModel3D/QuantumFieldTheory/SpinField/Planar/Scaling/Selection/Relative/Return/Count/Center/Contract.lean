module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Upper
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the protected local comparison yields contraction between
two layer diameters. The errors from the enclosing box vanish on exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open scoped ENNReal Topology

/-- The budget paid by the confined event in the local inequality. -/
def centerBudget (A : ℕ) : ℝ := 1 / (8 * (2 * (A : ℝ) + 1)^2)

/-- The gain in one diameter step. -/
def centerRate (A : ℕ) (K : ℝ) : ℝ := 1 / (2 * (1 + 4 * K * (2 * (A : ℝ) + 1)^2))

theorem centerRate_pos (A : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 < centerRate A K := by
  unfold centerRate
  positivity

theorem centerRate_lt_one (A : ℕ) {K : ℝ} (hK : 0 ≤ K) : centerRate A K < 1 := by
  have h : 0 ≤ 4 * K * (2 * (A : ℝ) + 1)^2 := by positivity
  unfold centerRate
  rw [div_lt_iff₀ (by positivity)]
  linarith only [h]

variable {Λ C : Finset Site} {a b : ↥Λ} {z : ℤ} {t l A : ℕ} {K ε : ℝ}

theorem center_contraction (hA : 2 ≤ A) (hK : 0 < K) (ht : t ≤ l) (hε : 0 ≤ ε)
    (ha : z < a.val 0) (hb : b.val 0 ≤ z) (hC : ∀ c ∈ C, c 0 = z)
    (hleft : ((↑((2 * l + 1)^2 : ℕ)) : ℝ≥0∞) * mass z t a b ≤
      (∑ c ∈ C, sample 1 a b (touch c l ∩ confined z c (A * l))) +
        ((↑((2 * l + 1)^2 : ℕ)) : ℝ≥0∞) * ENNReal.ofReal ε)
    (hlocal : ∀ c ∈ C, sample 1 a b (touch c l ∩ confined z c (A * l)) ≤
      4 * (ENNReal.ofReal (centerBudget A) * sample 1 a b (confined z c (A * l)) +
        ENNReal.ofReal K * sample 1 a b ((tight z t)ᶜ ∩ confined z c (A * l)))) :
    (mass z t a b).toReal ≤ (1 - centerRate A K) * (mass z (2 * (A * l)) a b).toReal + ε := by
  let d := mass z t a b
  let D := mass z (2 * (A * l)) a b
  let L₀ : ℝ≥0∞ := ↑((2 * l + 1)^2 : ℕ)
  let M₀ : ℝ≥0∞ := ↑((2 * (A * l) + 1)^2 : ℕ)
  let e := ENNReal.ofReal (centerBudget A)
  let k := ENNReal.ofReal K
  have hroom : t ≤ 2 * (A * l) := by
    have h := Nat.mul_le_mul_right l hA
    omega
  have hle : d ≤ D := by
    dsimp only [d, D]
    rw [mass_tight, mass_tight]
    exact sample_mono a b (tight_mono hroom)
  have hD : D ≠ ⊤ := by
    change mass z (2 * (A * l)) a b ≠ ⊤
    rw [mass_tight]
    exact sample_ne_top _ _ _
  have hL₀ : L₀ ≠ ⊤ := by unfold L₀; finiteness
  have hM₀ : M₀ ≠ ⊤ := by unfold M₀; finiteness
  have he : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hk : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiff : D - d ≠ ⊤ := ne_top_of_le_ne_top hD tsub_le_self
  have hW := sum_W (R := A * l) ha hb hC
  have hB := sum_B (R := A * l) ha hb hC hroom
  have hsum : (∑ c ∈ C, sample 1 a b (touch c l ∩ confined z c (A * l))) ≤
      4 * (e * (M₀ * D) + k * (M₀ * (D - d))) := by
    calc
      _ ≤ ∑ c ∈ C, (4 * (e * sample 1 a b (confined z c (A * l)) +
          k * sample 1 a b (confined z c (A * l) ∩ (tight z t)ᶜ))) := by
        refine sum_le_sum fun c hc => ?_
        simpa only [Set.inter_comm] using hlocal c hc
      _ = 4 * (e * (∑ c ∈ C, sample 1 a b (confined z c (A * l))) +
          k * (∑ c ∈ C, sample 1 a b (confined z c (A * l) ∩ (tight z t)ᶜ))) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := mul_le_mul_right (add_le_add (mul_le_mul_right hW _) (mul_le_mul_right hB _)) _
  have hsum' : L₀ * d ≤ 4 * (e * (M₀ * D) + k * (M₀ * (D - d))) + L₀ * ENNReal.ofReal ε :=
    hleft.trans (add_le_add hsum le_rfl)
  have hreal := ENNReal.toReal_mono (by finiteness) hsum'
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  have hbudget : 0 ≤ centerBudget A := by unfold centerBudget; positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hle hD, e, k, ENNReal.toReal_ofReal hbudget,
    ENNReal.toReal_ofReal hK.le, ENNReal.toReal_ofReal hε, L₀, M₀, ENNReal.toReal_natCast] at hreal
  push_cast at hreal
  let cL : ℝ := (2 * (l : ℝ) + 1)^2
  let cR : ℝ := (2 * ((A : ℝ) * l) + 1)^2
  let M : ℝ := (2 * (A : ℝ) + 1)^2
  have hcL : 0 < cL := by unfold cL; positivity
  have hM : 0 < M := by unfold M; positivity
  have hcoeff : cR ≤ cL * M := by
    have hh : 2 * ((A : ℝ) * l) + 1 ≤ (2 * (l : ℝ) + 1) * (2 * (A : ℝ) + 1) := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) l,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) l)]
    simpa only [cL, cR, M, mul_pow] using pow_le_pow_left₀ (by positivity) hh 2
  have hgap := sub_nonneg.mpr (ENNReal.toReal_mono hD hle)
  have hweighted := add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff
      (show 0 ≤ D.toReal from ENNReal.toReal_nonneg)) hbudget)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hgap) hK.le)
  change cL * d.toReal ≤ 4 * (centerBudget A * (cR * D.toReal) +
    K * (cR * (D.toReal - d.toReal))) + cL * ε at hreal
  have hbound := hreal.trans (add_le_add (mul_le_mul_of_nonneg_left hweighted
    (show (0 : ℝ) ≤ 4 by norm_num)) (show cL * ε ≤ cL * ε from le_rfl))
  have hlin : d.toReal ≤ (4 * centerBudget A * M) * D.toReal +
      (4 * K * M) * (D.toReal - d.toReal) + ε :=
    le_of_mul_le_mul_left (hbound.trans_eq (by ring)) hcL
  have heta : 4 * centerBudget A * M = 1 / 2 := by
    change 4 * (1 / (8 * M)) * M = 1 / 2
    field_simp [hM.ne']
    ring
  rw [heta] at hlin
  let q := 4 * K * M
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : 0 < 1 + q := by positivity
  have hrate : (1 - centerRate A K) * (1 + q) = 1 / 2 + q := by
    change (1 - 1 / (2 * (1 + q))) * (1 + q) = 1 / 2 + q
    field_simp [hq'.ne']
    ring
  change d.toReal ≤ (1 - centerRate A K) * D.toReal + ε
  apply le_of_mul_le_mul_right _ hq'
  rw [add_mul, mul_right_comm (1 - centerRate A K), hrate]
  change d.toReal ≤ 1 / 2 * D.toReal + q * (D.toReal - d.toReal) + ε at hlin
  nlinarith only [hlin, mul_nonneg hε hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
