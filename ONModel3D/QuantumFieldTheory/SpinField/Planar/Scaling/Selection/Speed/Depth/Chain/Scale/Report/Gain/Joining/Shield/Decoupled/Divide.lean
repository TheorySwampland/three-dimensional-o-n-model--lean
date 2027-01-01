module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
/-! Remove the exact number of paid powers from a graded activity. The estimate applies to a whole packet at the same price as the outside test. -/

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

open Metric

def divided (T : Reading W) (θ : Wide) (x : ℕ → N W) (m : ℕ) (z : ℂ) :=
  ∑' j, continuation T θ (x (m+j)) z * z^j

theorem Decoupled.divided {C M : ℝ} (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hr : 0 < r) (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
    (x : ℕ → N W) (m : ℕ)
    (hx : ∀ j, x j ∈ grade D.used (l+j))
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hp : ∀ j, ‖x j‖ ≤ M*C^j)
    (hd : δ⁻¹*C*r ≤ 1/2) :
    DifferentiableOn ℂ (Record.divided T θ x m) (ball 0 r) ∧
    ∀ z ∈ ball (0:ℂ) r,
      HasSum (fun j => continuation T θ (x (m+j)) z * z^j) (Record.divided T θ x m z) ∧
      ‖Record.divided T θ x m z‖ ≤
        2*(4*(2*(q.mean g)^(exponent F η c)*(δ⁻¹)^l*M)*(δ⁻¹*C)^m*
          exp (2*charge B δ η θ*r*n)) := by
  let p := 2*(q.mean g)^(exponent F η c)
  let E := exp (2*charge B δ η θ*r*n)
  let b := 4*(p*(δ⁻¹)^l*M)*(δ⁻¹*C)^m*E
  let u := fun (j : ℕ) (z : ℂ) => continuation T θ (x (m+j)) z * z^j
  have hq' := q.mean_nonneg fun i => (hg i).1
  have hδ := hq.positive
  have hp' : 0 ≤ p := by unfold p; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hb : 0 ≤ b := by unfold b; positivity
  have hs := hasSum_geometric_two.mul_left b
  have H (j : ℕ) := h.regular hq hg hn _ (hx (m+j)) hr hc
  have he (j : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) : ‖u j z‖ ≤ b*(1/2)^j := by
    unfold u
    rw [norm_mul,norm_pow]
    refine (mul_le_mul ((H j).2 z hz)
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le _) (by positivity)
      (by positivity)).trans ?_
    calc
      _ ≤ 4*(p*(δ⁻¹)^(l+(m+j))*(M*C^(m+j)))*E*r^j := by
        change 4*(p*(δ⁻¹)^(l+(m+j))*‖x (m+j)‖)*E*r^j ≤ _
        gcongr
        exact hp _
      _ = b*(δ⁻¹*C*r)^j := by unfold b; simp only [pow_add,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) hb
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hs.summable (F := u)
    (fun j => (H j).1.mul (differentiableOn_id.pow _)) isOpen_ball he,fun z hz => ?_⟩
  have hv := (Summable.of_norm_bounded hs.summable (fun j => he j z hz)).hasSum
  exact ⟨hv,(hv.norm_le_of_bounded hs (fun j => he j z hz)).trans_eq (mul_comm b 2)⟩

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
