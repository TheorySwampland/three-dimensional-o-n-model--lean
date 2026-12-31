module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first price and each subsequent increment have a common coefficient independent of the latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real
open Refined.Surface (Sample State)
open Refined.Cell (envelope)
open Refined.Section (Bound)
open Refined.Boundary (factor multiplier)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Dyadic (step)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W : Set ℂ} {κ a b s C R γ t D B y z : ℝ} {u v f : ℕ → ℝ}
    {n j k : ℕ} {p : ℂ}

local notation "P" => placed (planeNet G.net) s

def amount (n : ℕ) (C : ℝ) := 4 * (((n:ℝ)+1)*20) * multiplier 40 40 * C

theorem amount_pos (n : ℕ) (hC : 0 < C) : 0 < amount n C := by
  have := Boundary.multiplier_pos 40 40
  unfold amount
  positivity

def decay (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ C γ : ℝ)
    (W F E : Set ℂ) (a : ℝ) :=
  Four W F E (fun U => Bound M x Ω (envelope κ) U (2*a) a (Dyadic.cost C γ a))

def residual (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ)
    (W F E : Set ℂ) (u v : ℝ) := 2*(v-u) - offset M x Ω (envelope κ) W F E

theorem change [TopologicalSpace.SeparableSpace H] {u v g k : ℝ} (h : State G x s)
    (ha : 0 < a) (hC : 0 < C)
    (he : F ⊆ E) (hw : E \ F ⊆ ball p R)
    (hg : Away (ball p R) F E (2*a)) (hg' : Away (ball p R) F E a)
    (hc : decay P x G.vacuum κ C γ (ball p R) F E a)
    (hl : ShortAt (frontier (ball p R ∩ F)) a (((n:ℝ)+1)*(20*R)))
    (hl' : ShortAt (frontier (ball p R ∩ E)) a (((n:ℝ)+1)*(20*R)))
    (hu : Joint P x G.vacuum κ (2*a) (ball p R) F E u v)
    (hv : Joint P x G.vacuum κ a (ball p R) F E g k) :
    let r := residual P x G.vacuum κ (ball p R) F E
    |r u v - r g k| ≤ amount n C * R * a^γ := by
  have hm : min (2*a) a = a := min_eq_right (by linarith only [ha])
  have hi := Joint.compare (C := ((n:ℝ)+1)*(20*R)) h le_rfl (by linarith only [ha])
    (by unfold Dyadic.cost; positivity) he hw hg hg' hc.1 hc.2.1
    (by rwa [hm]) (by rwa [hm]) hu hv
  rw [hm,Dyadic.cost] at hi
  dsimp only [residual]
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos two_pos]
  apply le_of_mul_le_mul_right _ ha
  unfold amount
  linarith only [hi]

theorem first {u v : ℝ} (ha : 0 < a) (hb : a ≤ R) (hC : 0 < C) (hg : 0 < γ)
    (he : F ⊆ E) (hw : E \ F ⊆ ball p R)
    (hd : Away (ball p R) F E a) (hr : R ≤ 19*a)
    (hc : decay M x Ω κ C γ (ball p R) F E a)
    (hu : Joint M x Ω κ a (ball p R) F E u v) :
    |residual M x Ω κ (ball p R) F E u v| ≤ (4 * factor 40 * C) * R^γ * R := by
  have hi : ball p R ⊆ closedBall p (20*a) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [ha,hr]))
  have hx := hu.bound he hw hd hi (by unfold Dyadic.cost; positivity) hc
  refine hx.trans ?_
  rw [Dyadic.cost]
  have := Boundary.factor_pos 40
  have hR := ha.trans_le hb
  have hm := Real.rpow_le_rpow ha.le hb hg.le
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hb ha.le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
