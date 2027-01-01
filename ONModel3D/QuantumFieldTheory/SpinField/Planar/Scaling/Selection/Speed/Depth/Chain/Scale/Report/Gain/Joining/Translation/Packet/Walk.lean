module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Recursive

/-! Compare histories using only the unpriced table and the support powers. The fixed schedule will cancel identically. -/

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

variable {b' : ℂ → Reading} {α : ℂ}

def pass (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (b : ℂ → Reading)
    (V : Finset (Finset Site)) (t : ℂ) (T : Finset (Finset Site)) :=
  ∑ c : Choice m H S T, t^(size (V ∪ assemble c) - (size V + size T)) * b t (V ∪ assemble c)

def walk (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (b : ℂ → Reading) : Leaf
  | [] => fun t => b t ∅
  | V :: L => walk m H U (j+1) (pass m H (labels H U j) b V) L

theorem RegularTable.pass (hb : RegularTable b t) :
    RegularTable (Packet.pass m H S b V) t := by
  intro T
  exact analyticAt_fun_sum _ fun _ _ => (analyticAt_id.pow _).mul (hb _)

theorem walk_regular (hb : RegularTable b t) (L : History) :
    AnalyticAt ℂ (walk m H U j b L) t := by
  induction L generalizing j b with
  | nil => exact hb ∅
  | cons V L ih => rw [walk]; exact ih hb.pass

theorem walk_scale (h : ∀ T, b' t T = α * b t T) (L : History) :
    walk m H U j b' L t = α * walk m H U j b L t := by
  induction L generalizing j b b' with
  | nil => exact h ∅
  | cons V L ih =>
    rw [walk,walk]
    refine ih (fun T => ?_)
    rw [pass,pass,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [h,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
