module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Climb

/-! A finite vacuum tower only needs an estimate at its last scale. All intermediate reductions are computed. -/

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

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

variable {N : ℕ} {a : ℝ} {cost : Finset Site → ℝ}

variable {b q : ℂ → Reading} {L : History}

structure Plain (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A) : Prop where
  start : U 1 = Z.zone
  parents : ∀ i, 1 ≤ i → i < N+1 → (U i).image (Block.index 0 m) ⊆ U (i+1)

def plainBound (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A) (t : ℂ)
    (cost : Finset Site → ℝ) :=
  ∀ T ∈ packets H (labels H U (N+1)), T ≠ ∅ →
    ‖vacuumAt m H U Z t (N+1) T‖ ≤ ∏ X ∈ T, cost X

def Plain.tower [MeasurableSingletonClass A] (h : Plain m H U N Z)
    (g : Geometry m H r u δ) (hc : 0 ≤ c) (hn : ∀ X, 0 ≤ cost X)
    (hs : ∑ X ∈ labels H U (N+1), exp (c*ℓ)*cost X ≤ Real.log (3/2))
    (hp : plainBound m H U N Z t cost) : Tower Z t H m (N+1) ℓ c where
  radius := r
  spread := u
  slack := δ
  geometry := g
  charge := hc
  live := Nat.succ_pos _
  sites := U
  start := h.start
  parents := h.parents
  z := vacuumAt m H U Z t
  first := rfl
  transfer _ hi _ := vacuum_transfer g hi
  cost := cost
  nonnegative := hn
  small := hs
  empty := vacuum_empty g N
  top := hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
