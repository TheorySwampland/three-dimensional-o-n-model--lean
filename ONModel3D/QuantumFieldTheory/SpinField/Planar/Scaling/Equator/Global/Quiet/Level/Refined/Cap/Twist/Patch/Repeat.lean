module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Compare
import Mathlib.Tactic.Linarith

/-! Move the actual node through the allowed dilations and sum
the disjoint increments of the fixed comparison sweep. -/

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

theorem repeat_bound (hm : Seamless M) (hd : Cell.Dilates G) (v : Vacuum G.vacuum)
    (g : Sweep.Rate G ε C) (h : Fan.Panel p q u α w U V) (hw : w ≤ 1/10000)
    (h₁ : 16*u ≤ d) (h₂ : 100000*d ≤ w) (hc : 1000*d < ε*w)
    (hs : Selected e w r) :
    chargeAt G.vacuum (M (A ∩ B)) (join (M (A ∩ B)) (M (A \ closure B))) (M (B \ closure A)) ≤
      ENNReal.ofReal (16*u/d) *
        Piece.charge M G.vacuum (ball 0 1 ∩ ball e r) (Sweep.band e r d) (Sweep.exterior e r) +
      (ENNReal.ofReal (C*(1000*d/w)^((1:ℝ)/2)) +
        ENNReal.ofReal (C*(1000*d/w)^((1:ℝ)/2))) := by
  have ha : Apart (M A) (M (B \ closure A)) :=
    hm.planar.locality (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz))
  have hi : join (M (A ∩ B)) (M (A \ closure B)) ≤ M A :=
    join_le.mpr ⟨hm.planar.isotone inter_subset_left,hm.planar.isotone sdiff_subset⟩
  refine (chargeAt_le_of_interval v.unit le_rfl hi (ha.mono
    (hm.planar.isotone inter_subset_left) le_rfl) ha).trans ?_
  refine Sweep.duration hm v h.positive (by linarith only [h₁]) ?_
  intro t ht
  exact (show Scene p q u α w r d t U V from ⟨h,hw,hs,h₂,ht⟩).comparison hm hd v g hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
