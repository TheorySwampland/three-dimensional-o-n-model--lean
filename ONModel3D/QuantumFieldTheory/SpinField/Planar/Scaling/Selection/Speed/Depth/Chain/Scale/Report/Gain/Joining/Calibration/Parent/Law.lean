module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Linear

/-! In the physical chart the restored row reads precisely as
all single occupied defects plus the free kernel correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone vacuum)
open Cluster (Scheme)
open Lag (Collar)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J : ℝ}
    {η : Wide} {m n k : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site) (pad : A)
    (x : Bundle.Pair F u r) (q : ℝ)
    (c : Collar F u r (r*δ/10) n) (hw : (width m:ℝ) = F.ratio.val^(n+k))
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))

include hw hO hi c in
set_option maxHeartbeats 1100000 in
theorem read_row (hK : Central (zone m t) (rule hc 0))
    (hu : ∑ a, U a = vacuum F u η) (hz : ∀ i : Grid m, Aligned h o k x (address z i))
    {a : ℝ}
    (hs : ∀ i : Grid m, Bundle.extend F r g.room {address z i} (∑ j, d {address z i} j) =
      Bundle.view F u r a {address z i} x.1) (v : A) :
    view h o g.room z O r (row g l y p d z pad x q v) =
      (∑ i, view h o g.room z O r (old g l η z (zone m t) i d U pad (rule hc 0) v)) +
        changeRead l y p d z pad O v := by
  rw [row,Pi.add_apply,map_add,response_read g l y p d z pad hO hi hK,
    ordinary_read g l h o z _ c hw hO hi d U pad (rule hc 0) x q p hu hz hs,
    add_right_comm,← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [← map_add]
  exact congrArg _ (split_old z _ i pad g l η d U _ v p).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
