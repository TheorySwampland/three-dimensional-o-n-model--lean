module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Observation
import Mathlib.Tactic.Positivity

/-! Normalize each marked density by its input price. The entire source tuple loses at most one width, independently of its number of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Network.Eliminate (low)
open Acceleration.Support (Fiber)
open Letter.Period.Magnetic (N)
open Zoom (bareCost bare_high)
open Frontier.Letter.Pairing (complexity)
open Slot (price price_pos)
open Closure (pairing)
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {r α c : ℝ}
    {θ : Wide} {u : ℝ} {O : Set (Point 2)} {Q : FieldLaw 2} {Z : Field 2 → ℝ}

def paid (hr : 0 < r) (θ : Wide) (α : ℝ) (v : Input F r V → Field 2 → ℝ) :=
  fun w ω => (α ^ Flow.count (family F hr V w).2 / charge θ w) * v w ω

theorem paid_pair (hr : 0 < r) (θ : Wide) (α : ℝ) (v : Input F r V → Field 2 → ℝ)
    (μ : FieldLaw 2) (Z : Field 2 → ℝ) (w : Input F r V) :
    charge θ w * pairing μ (paid hr θ α v w) Z =
      α ^ Flow.count (family F hr V w).2 * pairing μ (v w) Z := by
  let a := α ^ Flow.count (family F hr V w).2 / charge θ w
  have he : paid hr θ α v w = a • v w := rfl
  have hr' : pairing μ (a • v w) Z = a * pairing μ (v w) Z := by
    simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_left_comm (Z _) a,integral_const_mul]
  rw [he,hr',← mul_assoc]
  exact congrArg (· * _) (mul_div_cancel₀ _ (charge_pos θ w).ne')

theorem bare_price (hr : 0 < r) (hA : 1 ≤ F.protect) (hs : r/2 < 1/2)
    (θ : Wide) (w : Input F r V) :
    bareCost F (family F hr V w) ≤ charge θ w * Real.exp θ.val := by
  let z := family F hr V w
  have hh : 0 ≤ complexity z := by unfold complexity; positivity
  have hl : Real.exp (-(θ.val*complexity z)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.nonneg hh))
  have he := (source F hr V).ratio_le w hA hs θ.nonneg
  rw [source,Acceleration.Start.layout_cost] at he
  refine (bare_high F θ z).trans ((mul_le_of_le_one_right (price_pos _ _ _).le hl).trans ?_)
  rw [mul_comm,← div_le_iff₀ (charge_pos θ w)]
  exact (le_abs_self _).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
