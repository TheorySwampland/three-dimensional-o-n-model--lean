module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition

/-! Enlarge the second window and the remote block by a fixed
physical margin. Although the cutoff between two probe sites can
be arbitrarily small, every admissible layer must stay outside the
entire enlarged band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open QFTInfra.Foundation
open Collision.Evolution (Band)
open Collision.Ring (Stack)
open Pole (remote)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)

def region (W : Peak.Windows) (R : ℝ) :=
  Metric.closedBall W.g (3*W.r) ∪ Metric.closedBall (remote R) (2*W.r)

def band (W : Peak.Windows) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : Band where
  ρ := min W.r δ
  set := region W R
  pos := lt_min W.pos hδ
  small := (min_le_left ..).trans (W.small.trans (by norm_num))
  time x hx := by
    have h₁ : min W.r δ ≤ W.r := min_le_left ..
    rcases hx with hx | hx
    · have hg := W.safe W.g (Or.inr (Metric.mem_closedBall_self
        (mul_nonneg zero_le_two W.pos.le)))
      have hb := Evolution.abs_time_sub_le_dist x W.g
      have he := abs_le.mp (hb.trans hx)
      constructor <;> linarith only [h₁,hg.1,hg.2.1,he.1,he.2]
    · have hb := Evolution.abs_time_sub_le_dist x (remote R)
      have he := abs_le.mp (hb.trans hx)
      rw [Pole.remote_zero] at he
      constructor <;> linarith only [h₁,W.small,he.1,he.2]

def base (W : Peak.Windows) (t : ℝ) := Stack.empty.push W.r W.first t

def probeSites (W : Peak.Windows) (n : ℕ) := W.second.sites n

structure Sites (W : Peak.Windows) (n : ℕ) (δ : ℝ) (P N : Legs) : Prop where
  pos : ∀ i ∈ P, i.2 ∈ probeSites W n
  neg : ∀ i ∈ N, i.2 ∈ probeSites W n
  sep : ∀ i ∈ P, ∀ j ∈ N, i.1 = j.1 → δ ≤ dist (point n i.2) (point n j.2)

def Close (W : Peak.Windows) (n : ℕ) (δ ε : ℝ) (F G : Reading) :=
  ∀ P N : Legs, Sites W n δ P N → P.length + N.length ≤ 6 → |F P N - G P N| ≤ ε

def scaleReading (t : ℝ) (F : Reading) : Reading := fun P N => t * F P N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
end
