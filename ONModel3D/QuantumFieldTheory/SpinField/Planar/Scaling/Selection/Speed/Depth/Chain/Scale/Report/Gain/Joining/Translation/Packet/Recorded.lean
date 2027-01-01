module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Initial

/-! The analytic continuation at a fixed marked set is the same one that enters the comparison of two finite launches. -/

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

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

variable {W : Finset Site} {f : Test A}

def continuation (m : ℕ) (hH : 0 ≤ H) (U : ℕ → Finset Site) (ℓ : ℕ)
    (Z : Tilt A) (R : Register Site) (w : Payments) (F : Finset Site → Record)
    (W : Finset Site) :=
  series m H U 1 (root m (R.current 0) W) (remaining Z hH R W) (bill w (F W) 1) (ℓ/4)

theorem Track.first (hH : 0 ≤ H) {F : Finset Site → Record}
    (h : Track x B v w 1 (firstRegister R m W) (remaining Z hH R W) (F W))
    (hn : ℓ/4 < n) (hr : ∀ i, R.parent i = Block.index 0 m) (hs : ∀ i, R.stops (i+1) = ∅)
    (he : F W [] t = modified Z t f W) (hu : x.sites = U) :
    Route x B v 1 (firstRegister R m W) (remaining Z hH R W) (modified Z t f W)
      (continuation m hH U ℓ Z R w F W t) := by
  have hh := h.route hn hr hs
  rw [he,readAt,hu,first_eq (hr 0) (hs 0),Nat.add_sub_cancel] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
