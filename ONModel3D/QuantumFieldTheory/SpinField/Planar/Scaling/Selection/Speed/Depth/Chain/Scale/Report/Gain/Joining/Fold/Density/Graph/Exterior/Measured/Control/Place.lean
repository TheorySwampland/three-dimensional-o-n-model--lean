module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Reserve one allowance for the old graph and every new marked or empty shell. The empty family is kept separate because it has no normalized tone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (sphere)
open Fold.Time (height extent Fits Enclosed)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}

open Magnetic.Word.Geometry (Allowed scene loc)
open QFTInfra.Foundation (Point radius)

variable {v : Flow.Family} {t t₀ : F.Tone} {z c : Point 2} {a : ℤ}


def Placed (t₀ : F.Tone) (z : Point 2) (a : ℤ) (v : Flow.Family) (R : ℝ) : Prop :=
  v.1 ≠ 0 → ∃ t : F.Tone, Measure.Scope t₀ t z a v R

theorem placed (hR : 1 ≤ R) (ha : |(a:ℝ)| ≤ R) (he : Enclosed F R c v)
    (hw : expense F.ratio.val v.2 ≤ R)
    (hc : radius (z+F.period^a • c-Limb.origin t₀) ≤ exp R) (hp : Room.Proper F v) :
    Placed t₀ z a v (allowance F * R) := by
  intro h
  obtain ⟨t,ht⟩ := Reconcile.Projection.exists_tone h hp.legal hp.tuned
  exact ⟨t,scope ht hR ha he hw hc⟩

def chainCost (F : Frame κ) :=
  Room.Line.outerCost F.ratio.val (Room.capSize F) 4 F.ends.unit.val

set_option maxHeartbeats 1200000 in
theorem size (hf : Fit F) (w : Flow.Family) (q : Sphere) (i : Fin F.ends.count) (n : ℕ) :
    expense F.ratio.val (Flow.join w (F.crown i ((w,q),n))).2 ≤
      expense F.ratio.val (pad w q).2 + (chainCost F + n*9) :=
  ((Room.fits_outer hf i).crown hf (Room.outer_size F i) w q n).size

def reserve (F : Frame κ) :=
  14 + |chainCost F| + (∑ i, cost F i) + log F.ratio.val

theorem generous (F : Frame κ) {R : ℝ} (hR : 1 ≤ R) :
    R+1 ≤ reserve F * R ∧
    (∀ n : ℕ, (n:ℝ) ≤ R → R+(chainCost F+n*9) ≤ reserve F * R) ∧
    ∀ i : Fin F.ends.count, ∀ n : ℕ, (n:ℝ) ≤ R →
      cost F i + (R+n*log F.ratio.val) ≤ reserve F * R := by
  have hC := le_mul_of_one_le_right (abs_nonneg (chainCost F)) hR
  have hA := abs_nonneg (chainCost F)
  have hs := sum_nonneg (s := univ) fun i _ => cost_nonneg F i
  have hs' := le_mul_of_one_le_right hs hR
  have hl := Real.log_nonneg F.ratio_ge
  have hl' := le_mul_of_one_le_right hl hR
  unfold reserve
  refine ⟨?_,fun n hn => ?_,fun i n hn => ?_⟩
  · linarith only [hs',hs,hC,hA,hR,hl,hl']
  · linarith only [hs',hs,hC,le_abs_self (chainCost F),hR,hl,hl',hn]
  linarith only [hs',single_le_sum (f := cost F) (fun i _ => cost_nonneg F i) (mem_univ i),
    hC,hA,hR,mul_le_mul_of_nonneg_right hn hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
