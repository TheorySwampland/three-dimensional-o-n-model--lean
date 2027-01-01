module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Family
import Mathlib.Tactic.Linarith

/-! Four supports describe the whole comparison sweep. The
clearance at a small fraction of the sweep thickness is uniform. -/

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

open Refined.Clearance (Family)
open Refined.Piece (Edge edge)
variable {s w : ℝ}

def supports (p : ℂ) (r d : ℝ) : Finset (ℂ × ℝ) :=
  {(0,1),(0,1+d)} ∪ {(p,r-d),(p,r)}

theorem support (hd : 0 < d) (hs : s^4 ≤ d) (hr : 2*d ≤ r) (hl : r ≤ 1/2) (p : ℂ) :
    Family (supports p r d) s 20 4 ∧ ∀ i ∈ supports p r d, i.2 ≤ 4 := by
  have h₁ : Family {(0,1),(0,1+d)} s 20 2 := by
    apply Twist.Circle.pair
    · constructor <;> dsimp <;> linarith only [hd,hs,hr,hl]
    · constructor <;> dsimp <;> linarith only [hd,hs,hr,hl]
    exact Twist.Circle.low (by dsimp; linarith only [hs])
  have h₂ : Family {(p,r-d),(p,r)} s 20 2 := by
    apply Twist.Circle.pair
    · constructor <;> dsimp <;> linarith only [hd,hs,hr,hl]
    · constructor <;> dsimp <;> linarith only [hd,hs,hr,hl]
    exact Twist.Circle.low (by dsimp; linarith only [hs])
  constructor
  · refine Twist.Circle.join h₁ h₂ ?_
    intro i hi j hj
    rw [dist_comm]
    apply Twist.Circle.low
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      dsimp <;> linarith only [hd,hs,hr,hl]
  intro i hi
  simp only [supports,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with (rfl|rfl)|(rfl|rfl) <;> dsimp <;> linarith only [hd,hr,hl]

theorem shape (hd : 0 < d) (hs : s ≤ d) (p : ℂ) (r : ℝ) :
    Packet.Shape (supports p r d) s (ball 0 1 ∩ ball p r) (band p r d) (exterior p r) := by
  have h₁ := edge (show (0,1) ∈ supports p r d by simp [supports])
  have h₂ := edge (show (0,1+d) ∈ supports p r d by simp [supports])
  have h₃ := edge (show (p,r-d) ∈ supports p r d by simp [supports])
  have h₄ := edge (show (p,r) ∈ supports p r d by simp [supports])
  refine ⟨isOpen_ball.inter isOpen_ball,(isOpen_ball.inter isOpen_ball).sdiff isClosed_closedBall,
    isOpen_ball.sdiff isClosed_closedBall,isBounded_ball.subset inter_subset_left,
    isBounded_ball.subset (sdiff_subset.trans inter_subset_left),
    isBounded_ball.subset sdiff_subset,disjoint_left.mpr fun _ hz hy =>
      hy.2 (ball_subset_closedBall hz.1),disjoint_left.mpr fun _ hz hy =>
      hy.2 (ball_subset_closedBall hz.2),h₁.inter h₄,?_,?_⟩
  · unfold band
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact (h₂.inter h₃).inter h₁.outside
  intro z hz y hy
  have hy' := lt_of_not_ge (fun h => hy.2 (mem_closedBall.mpr h))
  linarith only [hd,hs,hy',mem_ball.mp hz.1.2,dist_triangle y z p,dist_comm y z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep
end
