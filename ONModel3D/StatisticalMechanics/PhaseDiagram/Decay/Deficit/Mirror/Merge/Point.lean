module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Charge

/-! The grouped pointwise cumulant estimate. The rank integral is taken after translating
the groups apart in the auxiliary lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Family cum)
open Cumulant.Count (kernel kernel_eq)

variable {β ρ : ℝ} {a b : Fin N}

theorem last_power {n J d : ℕ} {W : ℝ} (hn : 1 ≤ (n:ℝ)) (hρ₀ : 0 ≤ ρ)
    (hρ : ρ ≤ 1.0001) (hj : Levels ((n:ℝ)^20) W J) :
    (W / ((n:ℝ)^20)^J)^(ρ*d) ≤ (n:ℝ)^(2440*d) := by
  have hn₀ := zero_lt_one.trans_le hn
  have h₁ : 1 ≤ W / ((n:ℝ)^20)^J := (one_le_div (by positivity)).2 hj.low
  have h₂ : W / ((n:ℝ)^20)^J ≤ ((n:ℝ)^20)^61 := (div_le_iff₀ (by positivity)).2 hj.high
  calc _ ≤ (((n:ℝ)^20)^61)^(ρ*d) := Real.rpow_le_rpow (by linarith) h₂ (by positivity)
    _ ≤ (((n:ℝ)^20)^61)^((2:ℝ)*d) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hj.base.le)
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    _ = _ := by
      rw [← Real.rpow_natCast ((n:ℝ)^20), ← Real.rpow_natCast (n:ℝ) 20,
        ← Real.rpow_natCast (n:ℝ) (2440*d), ← Real.rpow_mul hn₀.le, ← Real.rpow_mul hn₀.le]
      congr 1
      push_cast
      ring

/-- The entire cost of the first merge, for an arbitrary family of wide blocks. -/
theorem grouped_point (h : Setting β ν a b) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double a b ν) ρ C₀ R →
      ∀ W : ℝ, 1 ≤ W → W ≤ R → ∀ J, Levels ((n:ℝ)^20) W J →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 1 ≤ Fintype.card ι → Fintype.card ι ≤ n →
          ∀ (x y : ι → Site) (L : ι → List (Finset ι)), Region ((n:ℝ)^20) W x L →
            Offset W x y L → ∀ D : Finset (Finset (Option ι)), Family D →
              (∀ C ∈ D, none ∉ C) → (∀ i, ∃ C ∈ D, some i ∈ C) →
              (∑ C ∈ D, #C) ≤ Fintype.card ι → Wide ((n:ℝ)^20) J y D →
                |∏ C ∈ D, cum ν.toMeasure (fun j => j.elim (fun _ => 0) fun j => amp a b (x j)) C| ≤
                  (n:ℝ)^(3488 * Fintype.card ι) * (double a b ν R * (R/W)^ρ)^Fintype.card ι *
                    price W y := by
  obtain ⟨n₀,hr⟩ := grouped_record h (ε := 1/10^6) (by norm_num) (by norm_num)
    hρ₀ (by linarith) C₀
  refine ⟨max 15 n₀,le_max_left _ _,fun n hn R hR hrec W hw hwr J hj ι _ _ hd hdn x y L hL hy
    D hD hnone hcov hsum hwide => ?_⟩
  set d := Fintype.card ι
  have h₁ : 15 ≤ (n:ℝ) := by exact_mod_cast (le_max_left 15 n₀).trans hn
  have h₂ : 1 ≤ (n:ℝ) := by linarith
  have h₃ := le_self_pow₀ h₂ (by decide : 20 ≠ 0)
  have hh := hr n ((le_max_right _ _).trans hn) R hR hrec W J d hwr hj hd hdn ι x y L hL hy D hD
    hnone hcov hsum (((n:ℝ)^20)^(50*d) * price W y) fun t s hs => by
      simp only [Nat.cast_pow] at hs ⊢
      exact charge (h₁.trans h₃) ((Nat.cast_le.2 hdn).trans h₃) hρ₀ hρ hw hj hD hnone hcov hwide hs
  have hz := last_power (d := d) h₂ hρ₀ hρ hj
  have hb : 0 < double a b ν R := (Growth.profile h.state h.ne).double_pos _
  have hx := price_pos W y
  refine hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz
    (by positivity)) (by positivity)).trans_eq ?_)
  rw [← pow_mul, show 3488 * d = 48*d + 2440*d + 20*(50*d) by ring, pow_add, pow_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
