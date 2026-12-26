module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Square
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exponential square estimates for the two marginals. The two rates
are chosen to control the product in the absolute fourth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window

variable {m : ℕ} {β Δ : ℝ}

def centerRate (β : ℝ) := 1/(8*β)

def leafRate (β : ℝ) := (16*Real.exp 2)^2 / centerRate β

def threshold (β : ℝ) := 1/(8*leafRate β)

def constant (β : ℝ) := Real.exp (8*β*Real.cosh 1) *
  (4 * (ceiling (centerRate β) + ceiling (leafRate β)))

theorem centerRate_pos (hβ : 0 < β) : 0 < centerRate β := by
  unfold centerRate
  positivity

theorem leafRate_pos (hβ : 0 < β) : 0 < leafRate β := by
  have := centerRate_pos hβ
  unfold leafRate
  positivity

theorem threshold_pos (hβ : 0 < β) : 0 < threshold β := by
  have := leafRate_pos hβ
  unfold threshold
  positivity

theorem constant_pos (β : ℝ) : 0 < constant β := by
  unfold constant ceiling
  positivity

theorem centerRate_eq (hβ : 0 < β) : 8 * centerRate β * β = 1 := by
  unfold centerRate
  field_simp

theorem leafRate_le (hβ : 0 < β) {v : ℝ} (h : v ≤ threshold β) : 8 * leafRate β * v ≤ 1 := by
  have := leafRate_pos hβ
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 8 * leafRate β)).mp h

theorem center_square (m : ℕ) (Δ : ℝ) (hβ : 0 < β) (l : Bool) :
    Integrable (fun x => Real.exp (centerRate β * ‖x.1 l‖^2)) (law β m Δ) ∧
    (∫ x, Real.exp (centerRate β * ‖x.1 l‖^2) ∂law β m Δ) ≤ ceiling (centerRate β) :=
  transfer (f := fun z : ℂ => Real.exp (centerRate β * ‖z‖^2)) (center_preserving β m Δ l)
    (square hβ.le (centerRate_pos hβ).le (centerRate_eq hβ).le (by simp))

theorem leaf_square (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    (i : Arm) (j : Fin m) :
    Integrable (fun x => Real.exp (leafRate β * ‖x.2 i j‖^2)) (law β m Δ) ∧
    (∫ x, Real.exp (leafRate β * ‖x.2 i j‖^2) ∂law β m Δ) ≤ ceiling (leafRate β) :=
  transfer (f := fun z : ℂ => Real.exp (leafRate β * ‖z‖^2)) (leaf_preserving β hΔ i j)
    (square (time_pos hΔ j).le (leafRate_pos hβ).le
      (leafRate_le hβ ((time_le hΔ j).trans hm)) (by simp))

theorem last_square (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β) (i : Arm) :
    Integrable (fun x => Real.exp (leafRate β * ‖Polar.last (x.2 i)‖^2)) (law β m Δ) ∧
    (∫ x, Real.exp (leafRate β * ‖Polar.last (x.2 i)‖^2) ∂law β m Δ) ≤ ceiling (leafRate β) :=
  transfer (f := fun z : ℂ => Real.exp (leafRate β * ‖z‖^2)) (last_preserving β m hΔ i)
    (square (by positivity) (leafRate_pos hβ).le (leafRate_le hβ hm) (by simp))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
