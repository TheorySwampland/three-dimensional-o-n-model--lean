module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Seam
import Mathlib.Tactic.Linarith

/-! The two endpoint frames are separated from each other and
from the central display. Each deleted piece fits within a display
of the opposite curvature at the next scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Biarc Set Real Metric
open Strong.Opening (exterior exterior_open frameCharge)
open Refined.Cell (Seam)
open Corner (Rotations)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H}
    {D F Y Z : Set ℂ} {p u a l w c : ℝ} {f : Frame} {z : ℂ}

local notation "𝓜" => planeNet G.net

open Loop.Time

variable {R t : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

structure Fit (p l w R t : ℝ) : Prop where
  size : p ∈ small
  length : l ∈ Ioc 0 (p/100)
  thin : w ∈ Ioc 0 (l/1000000)
  frame : R ∈ Ioo (p/16) (p/8)
  hole : t ∈ Ioo (w/100) (w/50)

def patch (p a r : ℝ) := ball (endpoint p a) r

namespace Fit

variable (h : Fit p l w R t)

include h

theorem pos : 0 < t ∧ 0 < R :=
  ⟨by linarith only [h.thin.1,h.hole.1],by linarith only [h.size.1,h.frame.1]⟩

theorem outer (ha : |a| = 1) :
    closure (patch p a R) ⊆ domain p := by
  intro z hz
  have hd := norm_le_norm_sub_add z (endpoint p a)
  rw [endpoint_norm h.size ha] at hd
  have hi := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  rw [dist_eq_norm] at hi
  exact mem_ball_zero_iff.mpr (by linarith only [hi,hd,h.frame.2,h.size.1])

theorem far (ha : |a| = 1) (hy : ∀ z ∈ Y, ‖z‖ ≤ p/4) :
    Y ⊆ exterior (patch p a R) := by
  intro z hz hc
  have hd := norm_le_norm_sub_add (endpoint p a) z
  rw [endpoint_norm h.size ha,norm_sub_rev] at hd
  have hi := mem_closedBall.mp (closure_ball_subset_closedBall hc)
  rw [dist_eq_norm] at hi
  linarith only [hi,hd,h.frame.2,h.size.1,hy z hz]

theorem separated (ha : |a| = 1) :
    patch p (-a) t ⊆ exterior (patch p a R) := by
  intro z hz hc
  have he : dist (endpoint p a) (endpoint p (-a)) = 2*p := by
    have hs : endpoint p (-a) = -endpoint p a := by rw [endpoint,endpoint,neg_mul,Complex.ofReal_neg]
    rw [dist_eq_norm,hs,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2),endpoint_norm h.size ha]
  have hh := dist_triangle (endpoint p a) z (endpoint p (-a))
  rw [he,dist_comm (endpoint p a)] at hh
  have hi := mem_closedBall.mp (closure_ball_subset_closedBall hc)
  have ht : dist z (endpoint p (-a)) < t := mem_ball.mp hz
  linarith only [hi,ht,hh,h.size.1,h.length.2,h.thin.2,h.frame.2,h.hole.2]

theorem isolated (q : Lower.Source G τ V) (hr : Rotations G ξ)
    (hu : u ∈ angles) (ha : |a| = 1) (hy : ∀ z ∈ Y, ‖z‖ ≤ p/4)
    (hd : DualAt 𝓜 (model p u R t)) :
    Hinge.Isolated 𝓜 (cap p u) (patch p a R) (patch p a t) (patch p (-a) t)
      (exterior (domain p)) Y := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  refine ⟨⟨cap_open _ _,isOpen_ball,isOpen_ball,isBounded_ball,cap_seam m hr h.size _,
    Refined.Cell.disk m _ h.pos.2,Refined.Cell.disk m _ h.pos.1,
    endpoint_dual q h.size hu ha h.frame.2.le h.pos.1 hd⟩,ball_subset_ball ?_,h.separated ha,
    compl_subset_compl.mpr ((h.outer ha).trans subset_closure),h.far ha hy⟩
  linarith only [h.length.2,h.thin.2,h.frame.1,h.hole.2,h.size.1]

theorem fee (m : Seamless 𝓜) (hr : Rotations G ξ)
    (hu : u ∈ angles) (ha : |a| = 1) (f : Frame) (hc : Hinge.Paid x 𝓜 l w u c) :
    frameCharge x 𝓜 (exterior (cap p u)) (patch p a R)
      (cap p u ∩ patch p a R ∩ patch p a t) ≤ ENNReal.ofReal c := by
  have hm := endpoint_mark h.size hu ha
  have hz : ‖endpoint p a‖ ≤ 1/10 := by
    rw [endpoint_norm h.size ha]
    linarith only [short h.size]
  have hh := hm.display f hz (by linarith only [short h.size,h.length.2] : l ≤ 1/10)
    (by linarith only [h.frame.1,h.length.2,h.size.1] : 2*l ≤ R)
    (by linarith only [h.hole.2,h.thin.1,h.thin.2] : t ≤ l/1000000)
    (by linarith only [h.hole.2,h.thin.1] : 13*t ≤ w)
  have hf := hc _ _ _ hh
  rw [frameCharge,hm.other_arc f] at hf
  unfold patch
  rw [frameCharge,exterior_eq m hr isOpen_ball (small_end h.size ha h.frame.2.le)]
  exact hf

end Fit
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
