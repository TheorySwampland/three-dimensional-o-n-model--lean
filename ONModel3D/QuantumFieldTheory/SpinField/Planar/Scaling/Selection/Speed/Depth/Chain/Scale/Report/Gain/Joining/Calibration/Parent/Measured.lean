module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Socket

/-! At a singleton the readout of the prior unmarked operator
supplies all the tests needed for the sum restoration. -/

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
open Symmetry.Cube (probe)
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

def Aligned (h : Room F u η γ) (o : F.Tables) (k : ℕ) (x : Bundle.Pair F u r) (y : Site) :=
  ∀ W : Family, Mark.Book.Remote F W →
    probe h o W (Initial.Window.shrink h k (x.1.1 y)) = probe h o W (x.2 y)

theorem home_label (y : Site) (a : ℝ) :
    Bundle.home y (Bundle.view F u r a {y} x.1) = x.1.1 y := by
  rw [Bundle.view_singleton,Bundle.singleton,ContinuousLinearMap.comp_apply,Bundle.home_move,
    ContinuousLinearMap.comp_apply,Support.toSlot_single]
  rfl

include c hc hO hi in
theorem measured (hu : ∑ a, U a = vacuum F u η) (hz : Aligned h o k x (address z i))
    {a : ℝ}
    (hs : Bundle.extend F r g.room {address z i} (∑ j, d {address z i} j) =
      Bundle.view F u r a {address z i} x.1) :
    view h o g.room z O r (∑ a, old g l η z S i d U pad K a) =
      view h o g.room z O r (part g η z i q x) := by
  rw [all_labels _ _ _ _ _ _ _ _ _ _ hu,vacant g l h o z S i c hc hO hi,hs,
    home_label,read_part g h o c z i hO hi]
  exact hz _ (port_remote _ hO (open_cut g h c i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
