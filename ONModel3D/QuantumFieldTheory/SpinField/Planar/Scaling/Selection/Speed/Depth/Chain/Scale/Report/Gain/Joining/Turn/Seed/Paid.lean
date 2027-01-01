module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Addition

/-! Restoring a common margin leaves the kernel unchanged. A second
symmetry-preserving insertion can be added at the same width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

open Precision.Seed (Bare valid mark reduce)
open Precision.Seed.Bare (track)
open Precision.Count (Connected)

open Precision.Seed.Bare (Rooted)
open Acceleration.Euclidean (Operations)

variable {H δ C K : ℝ}

def Invariant (I : Rooted F u r H η θ B) :=
  ∀ (g : Group3) (X Y : Finset Site), X.image (site g.1) = Y →
    ∀ (hx : Connected H X) (hy : Connected H Y),
      Moves g (I.atSupport X hx) (I.atSupport Y hy)

def Symmetric (o : Operations F r H δ η θ C) :=
  ∀ (g : Group3) (X Y : Finset Site), X.image (site g.1) = Y →
    ∀ (hx : Connected H X) (hy : Connected H Y), Rotates g (o.insertion X hx) (o.insertion Y hy)

theorem Invariant.system {I : Rooted F (r*(1/2+δ)) r H η θ B} (h : Invariant I)
    (C L : ℝ) (hH : 0 ≤ H) : Symmetric (I.system C L hH) := by
  intro g X Y e hx hy
  have hh : Moves g (I.paid C L X hx) (I.paid C L Y hy) := h _ _ _ e hx hy
  exact unmarked e hh

theorem Invariant.add {I : Rooted F u r H η θ B} {J : Rooted F u r H η θ K}
    (h : Invariant I) (h' : Invariant J) : Invariant (I.add J) := by
  intro g X Y e hx hy a ha hb i x y hm f v hv
  simp only [Rooted.add_run,map_add,_root_.add_apply,mul_add]
  rw [h _ _ _ e hx hy a ha hb i x y hm f v hv,h' _ _ _ e hx hy a ha hb i x y hm f v hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
