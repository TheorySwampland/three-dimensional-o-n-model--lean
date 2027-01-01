module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Smooth

/-! Under a fixed positive price schedule every branch is a finite combination of the original normalized readings. -/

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

variable {σ η K : ℝ} {ω : ℕ → Finset Site → ℂ}

def fixed (ω : ℕ → Finset Site → ℂ) : Payments := fun i _ => ω i

def RegularTable (b : ℂ → Reading) (t : ℂ) := ∀ T, AnalyticAt ℂ (fun z => b z T) t

theorem RegularTable.step (h : RegularTable b t) :
    RegularTable (Packet.step m H U (fixed ω) j b V) t := by
  intro T
  simp only [Packet.step,fixed,append]
  exact analyticAt_const.mul (analyticAt_fun_sum _ fun _ _ =>
    (analyticAt_id.pow _).mul (h _))

theorem RegularTable.restore (h : RegularTable b t) :
    RegularTable (fun z => Packet.restore z (b z)) t :=
  fun T => (analyticAt_id.pow _).mul (h T)

theorem regular_sweep (hb : RegularTable b t) (hq : RegularTable q t) (L : History) :
    RegularTable (sweep m H U (fixed ω) j b q L) t := by
  induction L generalizing b q j with
  | nil => exact hq
  | cons V L ih =>
    rw [sweep]
    exact ih hb.step hb.step.restore

theorem regular_bill (hF : ∀ L, RegularTable (F L) t) (L : History) :
    AnalyticAt ℂ (bill (fixed ω) F j L) t := by
  induction L generalizing F j with
  | nil => exact hF [] ∅
  | cons V L ih =>
    rw [bill]
    exact (analyticAt_const (v := scale (ω j) V)).fun_mul (ih (F := follow F V) (j := j+1) (fun L => hF (V :: L)))

theorem Smooth.regular (hz : Smooth Z t) :
    Regular m H U 1 M D n (bill (fixed ω) (family m H U (fixed ω) Z f W) 1) t :=
  fun L _ _ => regular_bill
    (fun L => regular_sweep (hz.raw f W) (hz.modified f W) L) L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
