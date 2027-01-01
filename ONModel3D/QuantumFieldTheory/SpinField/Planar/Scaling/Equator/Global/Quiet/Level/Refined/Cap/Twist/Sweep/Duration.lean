module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Path
import Mathlib.Tactic.Linarith

/-! Repetition across the sweep pays the ratio of physical
thickness to duration. The total sweep is a single separated
planar charge and will use the packet estimate. -/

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

theorem union_le (m : Seamless M) (hd : 0 ≤ d) (p : ℂ) (r : ℝ) :
    M (path p r d d) ≤ join (M (ball 0 1 ∩ ball p r)) (M (band p r d)) := by
  have ho : IsOpen (ball (0:ℂ) (1+d) ∩ ball p (r-d)) := isOpen_ball.inter isOpen_ball
  refine (m.union_le (isOpen_ball.inter isOpen_ball) ho
    (isBounded_ball.subset inter_subset_left) (isBounded_ball.subset inter_subset_left)).trans
    (join_le.mpr ⟨le_join_left ..,?_⟩)
  rw [split m ho (isBounded_ball.subset inter_subset_left) 0 one_pos]
  exact join_le.mpr ⟨le_join_right ..,(m.planar.isotone (show
    (ball 0 (1+d) ∩ ball p (r-d)) ∩ ball 0 1 ⊆ ball 0 1 ∩ ball p r from
    fun _ hz => ⟨hz.2,ball_subset_ball (sub_le_self _ hd) hz.1.2⟩)).trans (le_join_left ..)⟩

theorem full (m : Seamless M) (h : Vacuum Ω) (hd : 0 ≤ d) (p : ℂ) (r : ℝ) :
    chargeAt Ω (M (path p r d 0)) (M (path p r d d)) (M (exterior p r)) ≤
      Piece.charge M Ω (ball 0 1 ∩ ball p r) (band p r d) (exterior p r) := by
  let N := ball 0 1 ∩ ball p r
  have hn : IsOpen N := isOpen_ball.inter isOpen_ball
  have hs : IsOpen (band p r d) := (isOpen_ball.inter isOpen_ball).sdiff isClosed_closedBall
  have ht : IsOpen (exterior p r) := isOpen_ball.sdiff isClosed_closedBall
  have h₁ : Disjoint N (band p r d) := disjoint_left.mpr
    fun _ hz hy => hy.2 (ball_subset_closedBall hz.1)
  have h₂ : Disjoint N (exterior p r) := disjoint_left.mpr
    fun _ hz hy => hy.2 (ball_subset_closedBall hz.2)
  have h₃ : Disjoint (band p r d) (exterior p r) := disjoint_left.mpr
    fun _ hz hy => hy.2 (ball_subset_closedBall (ball_subset_ball (sub_le_self _ hd) hz.1.2))
  have ha : Apart (M N) (M (exterior p r)) := m.planar.locality h₂
  have hb : Apart (M (band p r d)) (M (exterior p r)) := m.planar.locality h₃
  rw [path_zero _ _ hd]
  refine (chargeAt_le_of_interval h.unit le_rfl (union_le m hd p r) ha (ha.join_left hb)).trans_eq ?_
  exact (m.planar.matrix _ hn (isBounded_ball.subset inter_subset_left)).symmetry h.unit
    (m.planar.matrix _ hs (isBounded_ball.subset (sdiff_subset.trans inter_subset_left)))
    (m.planar.matrix _ ht (isBounded_ball.subset sdiff_subset)) (m.planar.locality h₁) ha hb

theorem duration (m : Seamless M) (h : Vacuum Ω) {u : ℝ} {a b : ℝ≥0∞}
    (hu : 0 < u) (hl : 4*u ≤ d/4)
    (hs : ∀ t ∈ Icc (4*u) (d-4*u),
      a ≤ chargeAt Ω (M (path p r d (t-4*u))) (M (path p r d (t+4*u))) (M (exterior p r)) + b) :
    a ≤ ENNReal.ofReal (16*u/d) *
      Piece.charge M Ω (ball 0 1 ∩ ball p r) (band p r d) (exterior p r) + b := by
  have hd : 0 ≤ d := by linarith only [hu,hl]
  have hp : MonotoneOn (fun t => M (path p r d t)) (Icc 0 d) :=
    fun _ _ _ _ hv => m.planar.isotone (path_mono p r d hv)
  have hm := Pivot.repeat_increment h (show 0 < 4*u by linarith only [hu]) hl hp
    (m.planar.locality (path_apart p r d hd))
    (m.planar.matrix _ (isOpen_ball.sdiff isClosed_closedBall)
      (isBounded_ball.subset sdiff_subset)) hs
  rw [show 4*(4*u) = 16*u by ring] at hm
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (full m h hd p r) bot_le) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep
end
