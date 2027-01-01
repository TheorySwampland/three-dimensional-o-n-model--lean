module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Ordinary

/-! Restoring the unmarked singleton sum is invisible to every
allowed reading at a real input satisfying the substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (vacuum)
open Slot (Mass Room)
open Cluster (Scheme)
open Lag (Collar)
open Initial.Place (Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ : ℝ} {n m k : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) (o : F.Tables)
    (z : Site) (S : Finset (Grid m)) (i : Grid m) (c : Collar F u r (r*δ/10) n)
    (hc : (width m:ℝ) = F.ratio.val^(n+k))
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    (pad : A) (K : Word A m → Law A)
    (x : Bundle.Pair F u r) (q : ℝ)

theorem bare_sum (p : Law A) (X : Finset Site) :
    ∑ j, bare d p X j = ∑ j, d X j := by
  rw [show bare d p X = fun a => (reference p X).mass a • ∑ i, d X i from rfl,
    ← sum_smul,Law.total,one_smul]

include c hc hO hi in
set_option maxHeartbeats 900000 in
theorem ordinary_read (p : Law A) (hu : ∑ a, U a = vacuum F u η)
    (hz : ∀ i : Grid m, Aligned h o k x (address z i)) {a : ℝ}
    (hs : ∀ i : Grid m, Bundle.extend F r g.room {address z i} (∑ j, d {address z i} j) =
      Bundle.view F u r a {address z i} x.1) (b : A) :
    view h o g.room z O r (ordinary g l η z S p d U pad K x q b) =
      ∑ i, view h o g.room z O r (old g l η z S i (bare d p) U pad K b) := by
  have he : view h o g.room z O r (∑ j, (∑ i, old g l η z S i (bare d p) U pad K) j) =
      view h o g.room z O r (∑ i, part g η z i q x) := by
    simp only [Finset.sum_apply]
    rw [sum_comm,map_sum,map_sum]
    refine sum_congr rfl fun i _ => measured g l h o z S i c hc hO hi
      (bare d p) U pad K x q hu (hz i) (a := a) ?_
    rw [bare_sum]
    exact hs i
  rw [ordinary,Precision.Lift.restoreSum,Precision.Activity.residue,map_add,map_sub,map_smul,map_smul,he,
    sub_add_cancel,Finset.sum_apply,map_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
