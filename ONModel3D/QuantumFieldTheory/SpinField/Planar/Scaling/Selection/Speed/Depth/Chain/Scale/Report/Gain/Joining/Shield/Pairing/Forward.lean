module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Grade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a test at the top width, redivide the available width for
each coefficient. The terminal estimate uses only the zero order
reading at the final width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ : Type} {F : Frame κ} {u r B b : ℝ} {X : Finset Site}
    {η θ : Wide} {l k n : ℕ}
    {D : Insertion F u r X η θ B} {T : Insertion.Reading F u r X}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℝ}

def baseRate (B : ℝ) (η θ : Wide) := 4 * Acceleration.Start.factor B (θ.val-η.val)

def evalTop (T : Insertion.Reading F u r X) (θ : Wide) (k : ℕ)
    (μ : N (Token F u r X)) := N.eval _ μ (T θ k)

theorem forward (hd : 0 < δ) (hu : δ ≤ 1) (hb : 0 ≤ b)
    (hs : Insertion.Scaled T η θ) (hv : D.Velocity T)
    (ht : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ w,
      |T a 0 w| ≤ b * (δ⁻¹)^(tag w).card)
    (P : V [×l]→L[ℝ] N (Token F u r X)) (v : Fin l → V)
    (hp : P v ∈ grade F u r X l) (hn : X.card ≤ n) (k : ℕ) :
    |evalTop T θ k (P v)| ≤ b * (δ⁻¹)^l * (‖P‖ * ∏ i, ‖v i‖) *
      coefficient (δ⁻¹ * baseRate B η θ) n k := by
  have hr : (D.operation (n+k)).Paired k (D.evaluate T (n+k)) := by
    have h := D.paired hs hv (n+k)
    exact ⟨fun j hj => h.relax j (by omega),fun j hj => h.insert j (by omega)⟩
  have he := derivative_bound hr (D.operation_expense (n := n+k) (by omega))
    (D.operation_local _) P v hp (B := b * (δ⁻¹)^(l+k)) (by positivity)
      (grade_cost hd hu hb ht D (n+k) k)
  have heq : D.evaluate T (n+k) 0 k (P v) = evalTop T θ k (P v) := by
    change N.eval _ (P v) (T (Acceleration.Start.width D.room (max (n+k) X.card) 0) k) = _
    rw [width_zero]
    rfl
  rw [heq] at he
  refine he.trans_eq ?_
  rw [baseRate,coefficient,coefficient,pow_add,mul_assoc δ⁻¹,mul_pow δ⁻¹]
  ring

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
