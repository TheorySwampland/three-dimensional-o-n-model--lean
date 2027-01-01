module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Gross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Double
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! The full double series converges on every fixed tuple of real exterior inputs, without any lower bound on the magnitude of the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Physical.TreeLaw (gross)

variable {C ρ : ℝ} {m p : ℕ} {E : Fin p → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {A : ℕ → ContinuousMultilinearMap ℝ E (N W)}
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hx : ∀ j y, A j y ∈ grade D.used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖A j‖ ≤ exp θ.val*C^j)
    (hd : δ⁻¹*C*|t| ≤ 1/2)

def values (T : Reading W) (θ : Wide) (A : ℕ → ContinuousMultilinearMap ℝ E (N W))
    (t : ℝ) (m : ℕ) (y : ∀ i, E i) :=
  diagonals T θ (fun j => A (m+j) y) t

include h hq hg hn hc hx hC hp hd

theorem Decoupled.values_sum (m : ℕ) (y : ∀ i, E i) :
    Summable (values T θ A t m y) := by
  refine h.absolute (x := fun j => A (m+j) y) (l := m) hq hg hn hc (fun j => hx (m+j) y) hC
    (show 0 ≤ exp θ.val*C^m * ∏ i, ‖y i‖ by positivity) ?_ hd
  intro j
  exact ((A (m+j)).le_opNorm y).trans
    ((mul_le_mul_of_nonneg_right (hp _) (by positivity)).trans_eq
      (by rw [pow_add]; ring))

theorem Decoupled.values_eq (m : ℕ) (y : ∀ i, E i) :
    (↑(∑' p, values T θ A t m y p) : ℂ) = Record.divided T θ (fun j => A j y) m t := by
  have hs := h.values_sum hq hg hn hc hx hC hp hd m y
  have ht := hs.hasSum.prod_fiberwise (g := fun j => series T θ (A (m+j) y) t * t^j)
    (fun j => ((h.sum hq hg hn hc le_rfl _ (hx (m+j) y)).1.mul_right (t^j)).congr_fun
      (fun k => by simp only [values,diagonals]; ring))
  rw [← ht.tsum_eq,Complex.ofReal_tsum,Record.divided]
  exact tsum_congr fun j => by rw [continuation_real,Complex.ofReal_mul,Complex.ofReal_pow]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
