module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Operation

/-! Reserve the labelled column cost before the small parameter is chosen.
The Euclidean trajectory uses the unmarked restriction of that same
position-resolved kernel at precisely the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration
open Acceleration.Support (Fiber slide measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
  {η θ : Wide} {x y z : Site}

open Precision.Count (Connected)
open Acceleration.Euclidean (Operations)

namespace Bare.Rooted

variable {H δ : ℝ} (D : Rooted F (r*(1/2+δ)) r H η θ B)

def ceiling (θ : Wide) (B C L : ℝ) := max B (max L (max C (2 * Real.exp θ.val)))

theorem reserve (θ : Wide) (B C L : ℝ) : L ≤ ceiling θ B C L :=
  (le_max_left _ _).trans (le_max_right _ _)

def paid (C L : ℝ) (X : Finset Site) (hx : Connected H X) :
    Bare F (r*(1/2+δ)) r X η θ (ceiling θ B C L) where
  run := (D.atSupport X hx).run
  one := (D.atSupport X hx).one.trans (le_max_left _ _)
  room := (D.atSupport X hx).room
  test := (D.atSupport X hx).test
  cost a ha hb i w := ((D.atSupport X hx).cost a ha hb i w).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (D.atSupport X hx).one) (le_max_left _ _) _)
      (add_nonneg (Nat.cast_nonneg _) (Start.cost_nonneg _ _)))

theorem paid_located (C L : ℝ) (hx : Connected H X) : (D.paid C L X hx).Located :=
  D.located_at hx

def system (C L : ℝ) (hH : 0 ≤ H) : Operations F r H δ η θ C where
  bound := ceiling θ B C L
  one := (D.paid C L _ (Register.singleton_connected hH 0)).one
  column := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  size := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  room := (D.paid C L _ (Register.singleton_connected hH 0)).room
  insertion X hx := (D.paid C L X hx).unmarked

theorem system_covariant (C L : ℝ) (hH : 0 ≤ H) : (D.system C L hH).Covariant := by
  intro z X Y e hx hy
  have h : Covariant e (D.paid C L X hx) (D.paid C L Y hy) := D.covariant e hx hy
  exact h.unmarked (D.paid_located C L hx)

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
