module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The total comparison sweep lasts d. The preparation estimate
with observation scale d/4096 therefore pays the squared ratio of
the full width to d, and one absolute logarithm of the thinner height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep

open Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (frameCharge)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {A B D E F N P Q S T X Y : Set ℂ} {r t R d : ℝ} {p z : ℂ}

local notation "W" => planeNet G.net

open Read.Dyadic (Detects)

theorem budget [TopologicalSpace.SeparableSpace H] (m : Seamless M)
    (hΩ : ‖Ω‖ = 1) (hv : Detects M Ω) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {p : ℂ} {r d u w : ℝ},
      ‖p‖ = 1 → 0 < u → u ≤ d → d ≤ w → w ≤ η → 2*d ≤ r → r ≤ 64*w →
      Piece.charge M Ω (ball 0 1 ∩ ball p r) (band p r d) (exterior p r) ≤
        ENNReal.ofReal (C * Log.loss u 30 * (w/d)^2) := by
  obtain ⟨η,C,hη,hC,h⟩ := Packet.uniform m hv 4
  refine ⟨min η (1/10000),Packet.coefficient C,by positivity,Packet.coefficient_pos hC,?_⟩
  intro p r d u w hp hu hl hw hη' h₁ h₂
  have hd := hu.trans_le hl
  have hs : 0 < Packet.small d := by unfold Packet.small; positivity
  have ht : Packet.small d ≤ d := by unfold Packet.small; linarith only [hd]
  obtain ⟨ha,hb⟩ := le_min_iff.mp hη'
  have hg : Packet.small d ≤ 1/10000 := ht.trans (hw.trans hb)
  have hf : Packet.small d ∈ Ioo (0:ℝ) η :=
    ⟨hs,by unfold Packet.small; linarith only [hd,hw,ha]⟩
  have hk := (Twist.Circle.small hs hg).trans ht
  obtain ⟨h₃,h₄⟩ := support hd hk h₁ (by linarith only [h₂,hb]) p
  have hb' : d ≤ 1 := by linarith only [hw,hb]
  have h₅ := h hf (show Packet.small d ≤ r by linarith only [hd,ht,h₁])
    (by linarith only [h₂,hb]) (show ‖p‖ ≤ 2 by linarith only [hp]) h₃ h₄
    (shape hd ht p r)
    (fun _ hz => (mem_ball.mp hz.1.2).le.trans (sub_le_self _ hd.le))
    (fun _ hz => (mem_ball_zero_iff.mp hz.1.1).le.trans (by linarith only [hb']))
    (V := M (ball 0 4)) (fun z hz => m.planar.isotone (fun y hy => mem_ball.mpr (by
      have hm := mem_ball.mp hz.1.1
      linarith only [dist_triangle y z 0,mem_ball.mp hy,hm,hg,hb'])))
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have hn : ‖(1 : H →L[ℂ] H)‖ ≤ Real.exp 1 := by
    rw [CStarRing.norm_one]
    exact Real.one_le_exp zero_le_one
  have he := h₅ 1 le_rfl 1 (one_mem _) hn (by simpa using hΩ)
  rw [one_apply_eq_self,one_pow,mul_one] at he
  exact he.trans (ENNReal.ofReal_le_ofReal
    (Packet.cost hu hl hb' (by linarith only [hd,h₁]) (by linarith only [h₂,hd,hw]) hC.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep
end
