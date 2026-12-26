module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Stable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Record

/-! The spacing required for the at most three strip tests at one scale. -/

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

open Cumulant.Model (Param choice)

variable {P : Param}

/-- The available translation radius, for any sub-block with at most `P.d` centers. -/
def reach (P : Param) (l : ℕ) : ℕ := travel P.d ⌈P.gap l⌉₊ P.K

/-- The denominator in the ratio of the displacement to the projection gap. -/
def divisor (P : Param) (l : ℕ) : ℝ := P.M^10 * P.ratio l ^ P.ε

/-- The empty width needed for the translation remainder to have the same gain
as a full projection gap. -/
def margin (P : Param) (l : ℕ) : ℕ := ⌈(reach P l : ℝ) * divisor P l⌉₊ + 1

/-- The spacing between two groups at this level. -/
def room (P : Param) (l : ℕ) : ℕ :=
  4 * (radius P l + P.M^l) + (margin P l + 4 * reach P l * 3)

theorem gap_pos (h : P.Fits) (l : ℕ) : 0 < P.gap l := by
  have hM := h.M_pos
  have h₁ := h.power l
  unfold Param.gap
  positivity

theorem margin_pos (P : Param) (l : ℕ) : 0 < margin P l := Nat.succ_pos _

theorem margin_rate (h : P.Fits) (l : ℕ) :
    (Source.gain * reach P l / margin P l)^P.K ≤ rate P l := by
  have hM := h.M_pos
  have h₁ := h.power l
  have hG : 0 < Source.gain := by norm_num [Source.gain]
  have hd : 0 < divisor P l := by unfold divisor; positivity
  have hm : 0 < (margin P l : ℝ) := by exact_mod_cast margin_pos P l
  have h₀ : (reach P l : ℝ) * divisor P l ≤ margin P l :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))
  refine pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hm hd).2 ?_) _
  rw [mul_assoc]
  exact mul_le_mul (by linarith) h₀ (by positivity) (by positivity)

theorem reach_le {d : ℕ} (hd : d ≤ P.d) (l : ℕ) : travel d ⌈P.gap l⌉₊ P.K ≤ reach P l := by
  unfold reach travel
  gcongr

/-- The norm budget also pays the mass of three successive reproductions. -/
theorem mass_budget {c : ℝ} (hc : 1125 ≤ c) {K : ℕ} (hK : 1 ≤ K) :
    (1 + 4 * (K:ℝ))^3 * mass K ≤ 1 + c * K^6 := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : 1 + 4 * (K:ℝ) ≤ 5 * K := by linarith
  have h₂ : mass K ≤ 9 * (K:ℝ)^3 := by unfold mass; linarith [one_le_pow₀ hk (n := 3)]
  calc _ ≤ (5 * (K:ℝ))^3 * (9 * (K:ℝ)^3) := by unfold mass at *; gcongr
    _ = 1125 * (K:ℝ)^6 := by ring
    _ ≤ 1 + c * K^6 := (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem gain_budget {l t : ℕ} (h : P.Fits)
    (hb : (1 + 4 * (P.K:ℝ))^3 * mass P.K ≤ 1 + P.Λ) (ht : t ≤ 3) :
    (1 + 4 * (P.K:ℝ))^t * rate P l * mass P.K ≤ P.gain l := by
  have h₁ : 1 ≤ 1 + 4 * (P.K:ℝ) := by simp
  have hm : 0 ≤ mass P.K := by unfold mass; positivity
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ ht) hm).trans hb) (rate_nonneg h l)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
