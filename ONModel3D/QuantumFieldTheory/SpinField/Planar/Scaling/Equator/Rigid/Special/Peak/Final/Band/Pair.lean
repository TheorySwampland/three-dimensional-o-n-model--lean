module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiply signed scalar factors while retaining one
half power of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window}
    {m E A G B H : ℝ} {p : Chart} {y z : Point 2}

structure Pair (H d a b : ℝ) : Prop where
  left : |a| ≤ H
  right : |b| ≤ H
  change : |a-b| ≤ H*d

namespace Pair

variable {a b c d r : ℝ}

theorem mono (h : Pair A r a b) (ha : A ≤ B) (hr : 0 ≤ r) : Pair B r a b :=
  ⟨h.left.trans ha,h.right.trans ha,
    h.change.trans (mul_le_mul_of_nonneg_right ha hr)⟩

theorem mul (h : Pair A r a b) (k : Pair B r c d) (_hr : 0 ≤ r) :
    Pair (2*A*B) r (a*c) (b*d) := by
  have ha := (abs_nonneg _).trans h.left
  have hb := (abs_nonneg _).trans k.left
  have hi : A*B ≤ 2*A*B := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) one_le_two
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h.left k.left (abs_nonneg _) ha).trans hi
  · rw [abs_mul]
    exact (mul_le_mul h.right k.right (abs_nonneg _) ha).trans hi
  exact (Optics.product h.left k.right k.change h.change).trans_eq (by ring)

theorem lipschitz (h₀ : |a| ≤ A) (h₁ : |b| ≤ A) (he : |a-b| ≤ A*‖y-z‖)
    (hd : ‖y-z‖ ≤ 1) : Pair A (√‖y-z‖) a b :=
  ⟨h₀,h₁,he.trans (mul_le_mul_of_nonneg_left (Optics.root_gain hd) ((abs_nonneg _).trans h₀))⟩

end Pair

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
