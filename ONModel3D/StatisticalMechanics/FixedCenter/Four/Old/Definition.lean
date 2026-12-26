module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Weighted
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial.Result

/-! A common constant for the pre-replacement observation moments and
the arrow-count tail. It depends only on the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ β B K : ℝ}

def upper (β : ℝ) := 1 + Buffer.constant β
def fourth (β : ℝ) := Buffer.weighted β (Buffer.moment β (4*2))
def D (β : ℝ) := 4 * (1 + 256*upper β + fourth β + fourth β)

theorem upper_pos (β : ℝ) : 0 < upper β :=
  add_pos zero_lt_one (Buffer.constant_pos β)

theorem fourth_pos (hβ : 0 < β) : 0 < fourth β :=
  add_pos (upper_pos β) (Buffer.moment_pos hβ _)

theorem D_pos (hβ : 0 < β) : 0 < D β := by
  have := upper_pos β
  have := fourth_pos hβ
  unfold D
  positivity

theorem upper_le (hβ : 0 < β) : upper β ≤ D β := by
  unfold D
  linarith only [upper_pos β, fourth_pos hβ]

theorem window (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ Buffer.threshold β) :
    (∫ x, Window.bound β x ∂Window.law β m Δ) ≤ upper β := by
  obtain ⟨hi, hb⟩ := Buffer.fourth hβ hΔ hm
  refine (integral_mono (Buffer.integrable_bound hβ hΔ hm)
    ((integrable_const (1:ℝ)).fun_add hi) (fun x => ?_)).trans ?_
  · nlinarith only [sq_nonneg (Window.bound β x ^ 2 - 1), sq_nonneg (Window.bound β x - 1)]
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl hb

theorem time_limit (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ Buffer.threshold β) (j : Fin m) :
    ((1:ℕ):ℝ) * Polar.time Δ j ≤ Buffer.threshold β := by
  rw [Nat.cast_one, one_mul, Polar.time]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hΔ.le) hm
  exact_mod_cast j.isLt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old
end
