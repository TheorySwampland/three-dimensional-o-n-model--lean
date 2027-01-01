module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Duration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Turn
import Mathlib.Tactic.Linarith

/-! The actual dilation moves all three parts of a node by
one vacuum-preserving motion. After comparison the original
charge is bounded by one sweep increment and two endpoint fees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped Pointwise
variable {α p q u w r d t σ R : ℝ} {U V : Set ℂ} {z y : ℂ}

local notation "e" => Fan.point α
local notation "x₀" => point e r σ
local notation "A" => Fan.before p q α V
local notation "B" => Fan.after p q α w U
local notation "b" => (1+t)

local notation "P" => (b • (A ∩ B))
local notation "S" => (b • A)
local notation "X" => (b • (B \ closure A))
local notation "Q" => Sweep.retained S e r d

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {C ε : ℝ}
local notation "M" => planeNet G.net

namespace Scene

variable (h : Scene p q u α w r d t U V)
include h

theorem scale_fee (hd : Cell.Dilates G) (hΩ : ‖G.vacuum‖ = 1) :
    chargeAt G.vacuum (M P) (M S) (M X) =
      chargeAt G.vacuum (M (A ∩ B)) (M A) (M (B \ closure A)) := by
  obtain ⟨L,hL,he⟩ := Table.conjugates h.pos (hd _ h.pos)
  have hb := isBounded_ball.subset h.toPanel.bounded
  have h₁ := he _ (h.old.1.inter h.new.1) (hb.subset (inter_subset_left.trans subset_union_left))
  have h₂ := he _ h.old.1 (hb.subset subset_union_left)
  have h₃ := he _ (h.new.1.sdiff (isClosed_closure (s := A)))
    (hb.subset (sdiff_subset.trans subset_union_right))
  rw [h₁,h₂,h₃,chargeAt_fixed L hΩ hL]
  rfl

theorem comparison (hm : Seamless M) (hd : Cell.Dilates G) (v : Vacuum G.vacuum)
    (g : Sweep.Rate G ε C) (hc : 1000*d < ε*w) :
    chargeAt G.vacuum (M (A ∩ B)) (M A) (M (B \ closure A)) ≤
      chargeAt G.vacuum (M (Sweep.path e r d (t-4*u)))
        (M (Sweep.path e r d (t+4*u))) (M (Sweep.exterior e r)) +
      (ENNReal.ofReal (C*(1000*d/w)^((1:ℝ)/2)) +
        ENNReal.ofReal (C*(1000*d/w)^((1:ℝ)/2))) := by
  obtain ⟨a,ha,h₁⟩ := h.endpoint (σ := 1) (by norm_num)
  obtain ⟨a',ha',h₂⟩ := h.endpoint (σ := -1) (by norm_num)
  have hlo : Disjoint S X := by
    rw [Set.disjoint_iff_inter_eq_empty,← smul_set_inter₀ h.pos.ne']
    have he : A ∩ (B \ closure A) = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz))
    rw [he,smul_set_empty]
  have hp : P ⊆ S := smul_set_mono inter_subset_left
  rw [← h.scale_fee hd v.unit]
  exact Sweep.compare hm v g (h.old.1.smul₀ h.pos.ne') (isBounded_ball.subset h.bounded)
    inter_subset_left hp hlo h.core h.toStep.pos (by linarith only [h.duration.1])
    (by linarith only [h.short,h.duration.1]) hc h₁ h₂ (h.pair ha ha')
    (cover (Fan.unit α) h.radius h.duration ha ha' h.bounded)

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
