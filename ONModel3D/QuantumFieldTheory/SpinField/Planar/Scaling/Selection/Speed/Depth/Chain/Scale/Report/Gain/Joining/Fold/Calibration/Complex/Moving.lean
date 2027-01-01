module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Apply both absolutely convergent sums to the same tuple. Restriction to the real axis recovers the original divided reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory Filter Metric
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Pairing (exponent)
open Real (exp)
open Acceleration.Scalar (Hull embed)
open Translation.Reversal (extend extend_norm extend_real)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}
    {C ρ : ℝ} {m p : ℕ} {E : Fin p → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {A : ℕ → ContinuousMultilinearMap ℝ E (N W)}
    {V : ContinuousMultilinearMap ℝ E (N W)}
    {v : ℂ → ∀ i, Hull (E i)} {z : ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Physical.TreeLaw (gross)

def moving (T : Reading W) (θ : Wide) (A : ℕ → ContinuousMultilinearMap ℝ E (N W))
    (m : ℕ) (v : ℂ → ∀ i, Hull (E i)) (z : ℂ) :=
  ∑' j, probe T θ (A (m+j)) (v z) z * z^j

theorem moving_real (T : Reading W) (θ : Wide) (A : ℕ → ContinuousMultilinearMap ℝ E (N W))
    (m : ℕ) {x : ∀ i, E i} (hx : v z = fun i => embed _ (x i)) :
    moving T θ A m v z = divided T θ (fun j => A j x) m z := by
  unfold moving divided
  refine tsum_congr fun j => ?_
  rw [hx,probe_real]


variable (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hr : 0 < r) (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
include h hq hg hn hr hc

theorem Decoupled.moving_bound (hx : ∀ j y, A j y ∈ grade D.used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖A j‖ ≤ exp θ.val*C^j)
    (hd : δ⁻¹*C*r ≤ 1/2) (m : ℕ)
    (hv : ∀ z ∈ ball (0:ℂ) r, AnalyticAt ℂ v z)
    {M : ℝ} (hM : 0 ≤ M) (hprice : ∀ z ∈ ball (0:ℂ) r, slotPrice (v z) ≤ M)
    (hz : z ∈ ball (0:ℂ) r) (j : ℕ) :
    ‖Record.probe T θ (A (m+j)) (v z) z * z^j‖ ≤
      (gross θ (q.mean g) (exponent F η c) (charge B δ η θ) r n / 4 *
        (δ⁻¹*C)^m * slotPrice (v z)) * (1/2)^j := by
  have hs := (h.probe hq hg hn hr hc (hx (m+j)) hv hM hprice).2 z hz
  have ha := q.mean_nonneg fun i => (hg i).1
  have hδ := hq.positive
  have ht := slotPrice_nonneg (v z)
  have he := pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le j
  rw [norm_mul,norm_pow]
  refine (mul_le_mul hs he (by positivity) (by positivity)).trans ?_
  rw [gross,abs_of_pos hr]
  have hh := Real.exp_pos (2*charge B δ η θ*r*n)
  calc
    _ ≤ 4*(2*(q.mean g)^(exponent F η c) * (δ⁻¹)^(m+j) *
        (exp θ.val*C^(m+j)) * slotPrice (v z)) *
        exp (2*charge B δ η θ*r*n) * r^j := by
          gcongr
          exact hp _
    _ = (4*8*(q.mean g)^(exponent F η c) * exp θ.val *
        exp (2*charge B δ η θ*r*n) / 4 * (δ⁻¹*C)^m * slotPrice (v z)) *
        (δ⁻¹*C*r)^j := by simp only [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
