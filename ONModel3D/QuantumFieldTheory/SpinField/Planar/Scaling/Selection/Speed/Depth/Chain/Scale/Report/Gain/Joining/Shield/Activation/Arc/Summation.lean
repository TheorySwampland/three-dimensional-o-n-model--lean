module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Sum

/-! Absolute convergence of both summations uses a radius independent of the ambient trial volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory Metric
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l m n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c : ℝ} {g : (I → Z) → ℝ}
    {H M : ℝ} {x : ℕ → N W} {z : ℂ}

theorem Decoupled.power_sum (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hc : exp (2*charge B δ η θ*‖z‖) ≤ 3/2) (u : N W) (hu : u ∈ grade D.used l) :
    HasSum (fun i => (N.eval W u (T θ i) : ℂ) * z^i) (continuation T θ u z) := by
  have he : 2*charge B δ η θ*|‖z‖| ≤ 2*charge B δ η θ*‖z‖ := by
    rw [abs_of_nonneg (norm_nonneg _)]
  have hs := (h.sum hq hg le_rfl hc he u hu).1
  refine (summable_norm_iff.mp ?_).hasSum
  refine (summable_norm_iff.mpr hs.summable).congr fun i => ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,norm_norm]

theorem Decoupled.sums (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hr : 0 < r)
    (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
    (hx : ∀ j, x j ∈ grade D.used j)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hp : ∀ j, ‖x j‖ ≤ M*H^j)
    (hd : δ⁻¹*H*r ≤ 1/2) (hz : z ∈ ball (0:ℂ) r) (m : ℕ) :
    (∀ j, HasSum (fun i => (N.eval W (x j) (T θ i) : ℂ)*z^i) (continuation T θ (x j) z)) ∧
      HasSum (fun j => continuation T θ (x (m+j)) z * z^j) (Record.divided T θ x m z) := by
  have hx' (j) : x j ∈ grade D.used (0+j) := by rw [Nat.zero_add]; exact hx j
  refine ⟨fun j => h.power_sum hq hg ?_ _ (hx j),
    ((h.divided hq hg le_rfl hr hc x m hx' hH hM hp hd).2 z hz).1⟩
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le
    (mul_nonneg zero_le_two (charge_nonneg D hq.positive)))).trans hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
