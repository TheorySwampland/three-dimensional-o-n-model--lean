module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative growth on the physical hyperbolic frame of one
node. The observer is divided into short packets entirely inside
the enlarged frame, while its common condition can be large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Real Set Metric
open Twist.Fan (Strip Step Panel point angle)
open Refined.Piece (Edge edge)
open Refined.Clearance (Family)
open scoped ComplexConjugate

variable {u p q s w a t b r R : ℝ} {z y : ℂ} {k n j : ℕ}
    {K : Finset (ℂ × ℝ)}

open Twist.Fan (radius before after)
open Refined.Blend (Growth)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}

def prepared (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (p q u R : ℝ)
    (k n j : ℕ) (A : ℝ) : Prop :=
  let W := Fan.window k R
  let E := before p q (angle k n j) (Fan.parent W n j)
  let F := after p q (angle k n j) (Fan.width k n) (W n j)
  Growth (M (Sheet.frame k u n j)) Ω (M (E ∩ F)) (M (E \ closure F)) (M (F \ closure E)) A 30

theorem price (hm : Seamless M) (hv : Read.Dyadic.Detects M Ω) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ {u c R : ℝ} {k N n j : ℕ},
      0 < k → Fan.width k 0 ≤ ε → 0 < u → u ≤ 1/8 → c ≤ 1/16 →
      Fan.Height k N c u → n ≤ N → j < count k n → R ∈ Icc (128:ℝ) 129 →
      prepared M Ω (radius u 1) (radius u 2) u R k n j
        (A * Log.loss u 30 * (Fan.width k n/u)^2) := by
  obtain ⟨ε,C,hε,hC,hp⟩ := Packet.uniform hm hv 7
  refine ⟨min ε (1/10000),Packet.coefficient C,by positivity,Packet.coefficient_pos hC,?_⟩
  intro u c R k N n j hk hw hu hl hc hh hn hj hR
  let a := Fan.angle k n j
  let w := Fan.width k n
  let s := Packet.small u
  have hs : 0 < s := by unfold s Packet.small; positivity
  have hv := Fan.panel (Fan.radius_gap hu hl).1 hk hc hh hn hj hR.1
  have ht : 16*u ≤ w := hv.thin
  have hy : w ≤ min ε (1/10000) := (Fan.narrower hk n).trans hw
  have hd : s ≤ w := by unfold s Packet.small; linarith only [hu,ht]
  have h₀ : s ∈ Ioo (0:ℝ) ε := by
    unfold s Packet.small
    exact ⟨hs,by linarith only [hu,ht,(le_min_iff.mp hy).1]⟩
  obtain ⟨hx,hb⟩ := family hv.toStrip
    (by linarith only [(Fan.radius_gap hu hl).2.1]) hR hk hj (le_min_iff.mp hy).2
      (show s^4 ≤ u/4 from (small hs (hd.trans (le_min_iff.mp hy).2)).trans
        (by unfold s Packet.small; linarith only [hu])) ht
  have h₁ := shape hv hd
  have hn' : ‖point a‖ ≤ 2 := by rw [Fan.unit]; norm_num
  have hg := hp h₀ (show s ≤ 4*w by linarith only [hd,hs])
    (by linarith only [(le_min_iff.mp hy).2]) hn' hx hb h₁
    (fun _ hz => hv.toCut.near hz)
    (fun z hz => (mem_ball_zero_iff.mp (hv.bounded (.inr hz.1))).le.trans
      (hv.outside.trans (by norm_num))) (V := M (Sheet.frame k u n j)) (fun z hz =>
        hm.planar.isotone (fun y hy => Sheet.arm hk hc hu hl hh hn hj hR z (.inr hz.1)
          (Metric.mem_closedBall.mpr (by
            have hy' := Metric.mem_ball.mp hy
            unfold s Packet.small at hy'
            linarith only [hu,hy']))))
  have hh' := Packet.cost hu le_rfl (show u ≤ 1 by linarith only [hl])
    (show 0 ≤ 4*w by linarith only [hs,hd]) (show 4*w ≤ 256*w by linarith only [hs,hd]) hC.le
  intro d h₁ Y h₂ h₃ h₄
  exact (hg d h₁ Y h₂ h₃ h₄).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hh' (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
