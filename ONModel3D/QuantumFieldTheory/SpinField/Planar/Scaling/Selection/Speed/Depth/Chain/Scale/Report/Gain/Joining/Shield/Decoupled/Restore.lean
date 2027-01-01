module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Divide
import Mathlib.Tactic.Ring
/-! Restore the suppressed powers on the real axis, including at the origin. The identity leaves a finite sum in each total degree. -/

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


def collected (T : Reading W) (θ : Wide) (x : ℕ → N W) (t : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), t^(n-i)*(t^i*N.eval W (x i) (T θ (n-i)))

theorem collected_sum {x : ℕ → N W} {m : ℕ} (hx : ∀ j < m, x j = 0)
    (ha : Summable (diagonals T θ x t)) :
    (t:ℂ)^m * Record.divided T θ x m t = ((∑' i, t^i * series T θ (x i) t : ℝ) : ℂ) := by
  have hs : Summable fun i => t^i * series T θ (x i) t := by
    apply (ha.prod.congr (fun i => ?_))
    change ∑' j, t^j * (t^i * N.eval W (x i) (T θ j)) = _
    rw [series,← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  rw [← hs.sum_add_tsum_nat_add m,sum_eq_zero (fun j hj => by
    simp only [hx j (mem_range.mp hj),series,map_zero,_root_.zero_apply,zero_mul,tsum_zero,mul_zero]),
    zero_add,Complex.ofReal_tsum,divided,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [Nat.add_comm j m,continuation_real,Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
  ring

theorem Decoupled.restore {x : ℕ → N W} {C M : ℝ} {m : ℕ}
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hx : ∀ j, x j ∈ grade D.used (l+j))
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hp : ∀ j, ‖x j‖ ≤ M*C^j)
    (hd : δ⁻¹*C*|t| ≤ 1/2) (ho : ∀ j < m, x j = 0) :
    HasSum (fun n => (collected T θ x t n : ℂ)) ((t:ℂ)^m * Record.divided T θ x m t) := by
  rw [collected_sum ho (h.absolute hq hg hn hc hx hC hM hp hd)]
  exact Complex.hasSum_ofReal.mpr (h.diagonal hq hg hn hc hx hC hM hp hd)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
