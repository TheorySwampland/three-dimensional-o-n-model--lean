module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Center

/-! The actual corrected channel still depends only on the permitted child marks of its parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}

open Network Network.Flow Calibration
open Slot (Room Mass)
open Parent (Entries Central)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Meet.Terminal (rule)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {κ C : Type} [Fintype C] {F : Frame κ} {γ L J₀ : ℝ}
    {η : Wide} (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {W : C → Mass F u}
    {K : Reference.Channel (width m) C} {hc : Meet.Mixing.Interior K}
    {b : Gap.Broad.Buffer F m u (Length.width F δ) t}
    {z : Gap.Broad.Solution b h o W hc J₀ L}
    {p₀ : Law C} {d : Entries C F (r*(1/2+δ)) r}
    {P : Site → Word C m → Law C}

theorem central (hP : Controlled l z p₀ d A P) (ht : 0 ≤ t) (hu : t < 1/2)
    (hk : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc)) :
    ∀ y ∈ A, Central (zone m t) (P y) := by
  intro y hy v w hv
  refine Law.ext (funext fun a => ?_)
  rw [hP y hy,hP y hy,Parent.is_central ht hu hk v w hv]
  refine congrArg (_ + ·) (z.edit.change_inner p₀ _ v w (fun i hi => hv i ?_) a)
  rw [Gap.Local.exact_radius m ht hu] at hi
  refine (Letter.Period.Magnetic.Report.zone_iff ht _).mpr fun j => ?_
  have hh := (box_mem_iff _ _).mp hi j
  refine le_trans ?_ (Nat.floor_le (show 0 ≤ t * width m by positivity))
  exact_mod_cast (abs_le.mpr hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
