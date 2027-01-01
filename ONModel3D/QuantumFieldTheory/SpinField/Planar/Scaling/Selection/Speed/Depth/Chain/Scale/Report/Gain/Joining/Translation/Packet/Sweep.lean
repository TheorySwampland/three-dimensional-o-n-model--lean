module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Seed

/-! Recompute each marked reading from the microscopic factors selected along its history. -/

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

def step (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (w : Payments) (j : ℕ)
    (b : ℂ → Reading) (V : Finset (Finset Site)) (t : ℂ) :=
  append m H (labels H U j) t (w j t) (b t) V

def sweep (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (w : Payments)
    (j : ℕ) (b q : ℂ → Reading) : Record
  | [] => q
  | V :: L => sweep m H U w (j+1) (step m H U w j b V)
      (fun t => restore t (step m H U w j b V t)) L

def family (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (w : Payments)
    (Z : Tilt A) (f : Test A) (W : Finset Site) : Record :=
  sweep m H U w 1 (rawMarked Z f W) (fun t => modified Z t f W)

theorem sweep_follow (V : Finset (Finset Site)) :
    follow (sweep m H U w j b q) V = sweep m H U w (j+1) (step m H U w j b V)
      (fun t => restore t (step m H U w j b V t)) := by
  funext L
  rw [follow,sweep]

def reaches (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ)
    (M : Finset Site) (D : Finset (Finset Site)) (T : Finset (Finset Site)) : History → Prop
  | [] => T ∈ packets H D
  | V :: L => V ∈ branches m H (labels H U j) D M ∧
    reaches m H U (j+1) (nextMark m M V) (remainder m H U j M V) T L

def markedBound (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (w : Payments)
    (Z : Tilt A) (f : Test A) (W M : Finset Site) (hH : 0 ≤ H) (N : ℕ) (t : ℂ)
    (B : ℝ) (cost : Finset Site → ℝ) :=
  ∀ L : History, L.length = N → ∀ T,
    reaches m H U 1 (root m M W) (remaining Z hH (seedRegister m M) W) T L →
    ‖family m H U w Z f W L t T‖ ≤ B/4 * ∏ X ∈ T, cost X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
