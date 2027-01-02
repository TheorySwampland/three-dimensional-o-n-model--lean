module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A residual may be evaluated on the exit from a smaller domain. The charge counts the size of that domain and the order, with no dependence on the domain where the residual originated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (width width_lower width_upper)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T U : Reading W} {x : ℕ → N W} {t z : ℝ} {m n : ℕ}
open Acceleration.Start (geometric_count)
variable {C Z P : ℝ} {l k i q : ℕ}
    (hd : D.closed) (hC : 1 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i))
    (hZ : D.unitCost C ≤ Z) (hP : 0 ≤ P) (hU : ∀ i, ‖U η i‖ ≤ P * Z^i)

include hd hC hx hZ hU

theorem delay (l k i q : ℕ) :
    ‖sign k * N.eval _ (endpoint D x l k i) (U η q)‖ ≤
      Z^X.card * P * Z^(l+k+i+q) := by
  have h₁ := D.unitCost_one hC
  have h₂ := zero_le_one.trans (h₁.trans hZ)
  have he : ‖sign k • endpoint D x l k i‖ ≤ Z^(X.card+(l+k+i)) := by
    rw [endpoint,← D.exit_history x hd (show k ≤ l+k+i by omega) le_rfl]
    have hp := D.one_bound x hC hx (show l ≤ l+k+i by omega) (show k ≤ l+k+i-l by omega)
    rw [show l+k+i-l-k = i by omega] at hp
    exact hp.trans ((pow_le_pow_left₀ (zero_le_one.trans h₁) hZ _).trans
      (pow_le_pow_right₀ (h₁.trans hZ) (by omega)))
  have hs := (N.norm_pair (sign k • endpoint D x l k i) (U η q)).trans
    (mul_le_mul he (hU q) (norm_nonneg _) (by positivity))
  rw [map_smul,_root_.smul_apply,smul_eq_mul,pow_add] at hs
  exact hs.trans_eq (by rw [pow_add Z (l+k+i)]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
