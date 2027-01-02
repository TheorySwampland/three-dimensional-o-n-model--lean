module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Domain

/-! A local signed input vanishes through a specified order when tested against every separated exterior graph. Dirac tests suffice, including after a price change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Precision.Shuffle (splitAt)

def Silent (T : Tables F u r) (a : Wide) (Z : Finset Site) (μ : Input F u r X)
    (m : ℕ) : Prop :=
  ∀ {Y V : Finset Site}, Disjoint Z Y → ∀ (h : RoomFor r u u u X Y V)
    (ν : Space F u r Y) (j : ℕ), j ≤ m → value h a μ ν (T V) j = 0

variable {m : ℕ} {Z : Finset Site} {μ : Input F u r X} {T : Tables F u r}

theorem Silent.lower (he : Silent T a Z μ m) {j : ℕ} (hj : j ≤ m) : Silent T a Z μ j :=
  fun {_ _} hd h ν _ hk => he hd h ν _ (hk.trans hj)

variable (h : RoomFor r u u u X Y V) (a : Wide) (μ : Input F u r X)
    (P : Reading F u r V) (m : ℕ)

def exterior : Table.Map (Fiber F u r Y) :=
  splitAt m fun i j => N.average (μ i) (together h.swap a (P a j))

theorem value_exterior (hp : ∀ j, Stack.Symmetric a (P a j)) (ν : Space F u r Y) :
    value h a μ ν P m = N.eval _ ν (exterior h a μ P m) := by
  rw [value,exterior,splitAt,splitAt,map_sum]
  refine sum_congr rfl fun i _ => ?_
  exact pair_swap h a (μ i) ν (hp (m-i))

theorem value_dirac (hp : ∀ j, Stack.Symmetric a (P a j))
    (he : ∀ z, value h a μ (N.dirac z) P m = 0) (ν : Space F u r Y) :
    value h a μ ν P m = 0 := by
  have hx : exterior h a μ P m = 0 := by
    refine Table.ext fun z => ?_
    exact (value_exterior h a μ P m hp (N.dirac z)).symm.trans (he z)
  rw [value_exterior h a μ P m hp,hx,map_zero]

theorem Step.cancel (s : Step η θ)
    (hp : ∀ j, Stack.Symmetric s.b (P s.b j))
    (he : ∀ ν : Space F u r Y, value h s.b μ ((s.hold (Subset.refl Y)).push ν) P m = 0)
    (ν : Space F u r Y) : value h s.b μ ν P m = 0 := by
  refine value_dirac h s.b μ P m hp (fun z => ?_) ν
  have hz := he (N.dirac z)
  rw [value_exterior h s.b μ P m hp,Channel.push_dirac] at hz
  rw [value_exterior h s.b μ P m hp]
  change N.eval _ (damp F (s.a.val-s.b.val) z.val • N.dirac z) _ = 0 at hz
  rw [map_smul,_root_.smul_apply,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
