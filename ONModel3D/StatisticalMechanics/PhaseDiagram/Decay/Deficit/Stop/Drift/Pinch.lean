module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Moving
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Motion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Charge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The simultaneous bounds on the static phase tables. For the first coefficient the
fourth sums on the faces will suffice. For the second the initial third cumulant supplies
the stronger power on a single column. See positive/pinch.md (6), positive/creation.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale)

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {K m d J ℓ : ℕ} {Λ : Scale V} {l a θ γ σ x : ℝ}

/-- The height of a face as a finite coordinate. -/
def height (Λ : Scale V) (x : V) : Fin (Λ.T+1) := ⟨Λ.height x,Nat.lt_succ_of_le (Λ.height_le x)⟩

/-- The four bounds of a phase table before attaching the observation and its endpoints. -/
structure Pinched (Λ : Scale V) (p : C → V) (T : Fin m → Matrix V C ℝ) (a θ γ : ℝ) : Prop where
  nonneg : 0 ≤ a
  plain : size p T none ≤ a
  mark : ∀ k, 2^k ≤ Λ.T+1 → ∀ c < 2^k,
    size p T (some (zone Λ k c)) ≤ a * (((1:ℝ)/2)^k)^θ
  sum : ∀ k, 2^k ≤ Λ.T+1 →
    Low.quad (fun c : Fin (2^k) => size p T (some (zone Λ k c))) ≤ a * (((1:ℝ)/2)^k)^γ
  face : ∀ k, 2^k ≤ Λ.T+1 →
    Low.phaseCharge T (Cut.faceCell (height Λ) k) ≤ a * ((2:ℝ)^k)^(-γ)

/-- The common cost of a static piece, before the original mark. -/
def phasePrice (l a : ℝ) : ℝ := 16 * √l * a

theorem phasePrice_bound (ha : 0 ≤ a) (hθ : θ ≤ 1) (l : ℝ) :
    2 * 4^θ * (√2 * √l * a) ≤ phasePrice l a := by
  have h₁ : (4:ℝ)^θ ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ).trans_eq
    (Real.rpow_one _)
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  calc _ ≤ 2 * 4 * (2 * √l * a) := by gcongr
    _ = _ := by unfold phasePrice; ring

theorem phasePrice_plain (ha : 0 ≤ a) (l : ℝ) : √2 * √l * a ≤ phasePrice l a := by
  have h₁ := phasePrice_bound ha (show (0:ℝ) ≤ 1 by norm_num) l
  rw [Real.rpow_zero] at h₁
  have h₂ : 0 ≤ √2 * √l * a := by positivity
  linarith

theorem phasePrice_mark (ha : 0 ≤ a) (l : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (he : 2*σ ≤ θ) :
    Cut.staticPrice l a (a * x^θ) ≤ phasePrice l a * x^σ := by
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hx hx1 he
  have h₂ : x^(2*σ) = (x^σ)^2 := by
    rw [mul_comm,← Real.rpow_natCast,← Real.rpow_mul hx.le]; norm_num
  rw [h₂] at h₁
  refine Real.sqrt_le_iff.mpr ⟨by unfold phasePrice; positivity,?_⟩
  calc _ = (√2)^2 * 2 * (√l*a)^2 * x^θ := by ring
    _ = 4*(√l*a)^2 * x^θ := by rw [Real.sq_sqrt (by norm_num)]; ring
    _ ≤ 4*(√l*a)^2 * (x^σ)^2 := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by unfold phasePrice; nlinarith [sq_nonneg (√l * a * x^σ)]

theorem phasePrice_interp (ha : 0 ≤ a) (l : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (he : 10*σ ≤ θ) :
    (phasePrice l a)^(1-(1/10:ℝ)) * (√2*√l*(a*x^θ))^(1/10:ℝ) ≤ phasePrice l a * x^σ := by
  have h₁ : 0 ≤ phasePrice l a := by unfold phasePrice; positivity
  have h₂ := phasePrice_plain ha l
  rw [← mul_assoc _ a,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx.le, ← mul_assoc]
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 1/10)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg h₁ _))
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 (show σ ≤ θ*(1/10) by linarith))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg h₁ (by norm_num) (by norm_num),sub_add_cancel,Real.rpow_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
