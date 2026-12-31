module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.First

/-! Use the actual private letter expectation on the full trial. Only the numerator is restricted to the unchosen, unmarked sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (pieces average initial)
open Attach (observe choice sheet)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (U : Tilt A) (t : ℂ)

def unmarked (D : Finset (Finset Site)) : ℂ :=
  average U (∏ i ∈ support D, Vacuum.initial U t i)

def modified (f : Test A) (V : Finset Site) (D : Finset (Finset Site)) : ℂ :=
  average U ((Attach.marked U f * choice U t V) * ∏ i ∈ support D, Vacuum.initial U t i)

theorem full [MeasurableSingletonClass A] (hH : 0 ≤ H) :
    total H (pieces (lattice H) U.zone) (unmarked U t) = U.partition t := by
  rw [total,Vacuum.start,Vacuum.single_eq,prod_one_add,map_sum]
  exact opening hH U.zone (fun Y => average U (∏ i ∈ Y, Vacuum.initial U t i))

theorem restricted (hH : 0 ≤ H) (f : Test A) (V W : Finset Site) :
    total H (pieces (lattice H) W) (modified U t f V) =
      average U (Attach.marked U f * (choice U t V * sheet U t W)) := by
  rw [total,sheet,prod_one_add,← mul_assoc,mul_sum,map_sum]
  exact opening hH W (fun Y =>
    average U ((Attach.marked U f * choice U t V) * ∏ i ∈ Y, Vacuum.initial U t i))

theorem original [MeasurableSingletonClass A] (hH : 0 ≤ H) (f : Test A) (V W : Finset Site) :
    observe U t f (choice U t V * sheet U t W) =
      value H (pieces (lattice H) U.zone) (pieces (lattice H) W)
        (unmarked U t) (modified U t f V) := by
  rw [value,full U t hH,restricted U t hH,observe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
