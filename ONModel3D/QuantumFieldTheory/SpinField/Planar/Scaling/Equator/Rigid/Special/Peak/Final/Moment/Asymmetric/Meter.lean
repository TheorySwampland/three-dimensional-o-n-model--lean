module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the small band coefficient separate from the unit cost of the
initial signal. It can be smaller than one in a growing physical unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

structure Meter (F : Frame) (R : ℝ) (z : Site) (f : Point 2 → ℝ)
    (X Y : Observable) (B M J L P H : ℝ) : Prop extends Outer.Window F R z f X Y B M J L P where
  nonneg : 0 ≤ H
  light : ∀ s ≥ (1:ℝ), ∀ t ∈ Icc s (2*s), ∀ D,
    F.CoversField (F.band s t 0 (field F R z f)) D →
    Price.mean D (F.site (F.removed s 0 (field F R z f)))
      (fun σ => |F.weight (F.band s t 0 (field F R z f)) σ - 1|) ≤ H*s^(-5/4:ℝ)

namespace Meter

variable (h : Meter F R z f X Y B M J L P H)
include h

theorem positive : PositiveSource (field F R z f) B := h.toWindow.positive

theorem charge (e : Center.Window F k) (hw : t ∈ Icc k (2*k)) :
    Paid (F.bandSites k 0) (F.site (F.removed k 0 (field F R z f)))
      (extra F (field F R z f) k t) (H*k^(-5/4:ℝ)) := by
  have hp := zero_lt_one.trans_le e.scale
  have hf := (h.positive.band F 0 hp hw.1).toCompactSource
  have hd := Frame.band_sites hp hw (by linarith only [e.large]) e.tolerance 0 (field F R z f)
  apply Paid.direct ((Frame.covered_weight e.smooth.1 hf).sub (.of_continuous continuous_const))
  · intro σ τ he
    exact congrArg (fun x => x-1) (hd.weight_support e.smooth.1 hf.integrable he)
  exact fun D hD => h.light k e.scale t hw D (hd.mono hD)

theorem product (e : Center.Window F k) (hw : t ∈ Icc k (2*k))
    (hc : Shield.Packing C n) (hn : n ≤ Center.pin F) :
    Paid (box (Center.screen F k-1)) (F.site (F.removed k 0 (field F R z f)))
      (X * extra F (field F R z f) k t) (C*M*(H*k^(-5/4:ℝ))) := by
  have ha := Frame.site_nonneg e.smooth.1 (h.positive.removed F k 0).nonneg
  exact (hc.mul hn ha e.center e.outside (h.paid k e.scale) (h.charge e hw)).extend
    (Finset.union_subset (Cut.box_subset e.margin) e.enclosed)

end Meter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
