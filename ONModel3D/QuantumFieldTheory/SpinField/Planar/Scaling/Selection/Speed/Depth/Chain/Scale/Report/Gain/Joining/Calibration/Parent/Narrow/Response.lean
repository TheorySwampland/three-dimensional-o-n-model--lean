module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Response

/-! Evaluate the correction on a narrow exterior using the same selected trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow

open Finset Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution Trial)
open Meet.Terminal (rule)
open Symmetry.Cube (probe delayed)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J : ℝ}
    {η : Wide} {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site) (pad : A)
    {O : Family} (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))

include hi hO in
set_option maxHeartbeats 1500000 in
theorem response_read (hK : Central (zone m t) (rule hc 0)) (a : A) :
    view h o g.room z O r (response l y p d z a) =
      (∑ i, view h o g.room z O r
        (old g l η z (zone m t) i (marked d p) U pad (rule hc 0) a)) +
        changeRead l y p d z pad O a := by
  let T : Trial F u A m := ⟨pad,delayed F (l.index+1) O,
    outside l hO,p,inputs l h m d z⟩
  have he : T.source = inputs l h m (marked d p) z := based l h d z p
  rw [response,restored l h o hi hO g.room z]
  have hy := y.exact T a
  change probe h o (delayed F (l.index+1) O) (y.output T.source a) = _
  change _ = probe h o (delayed F (l.index+1) O) (y.output T.source a) at hy
  rw [← hy]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
  change (∑ w, Gap.Array.change (zone m t) pad
      (b.test i η h.fit.one (probe h o (delayed F (l.index+1) O)))
      U (T.source i) i w * (rule hc 0 w).mass a) = _
  rw [he]
  exact variation g l z i h o b hO hi d U pad a p hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow
end
