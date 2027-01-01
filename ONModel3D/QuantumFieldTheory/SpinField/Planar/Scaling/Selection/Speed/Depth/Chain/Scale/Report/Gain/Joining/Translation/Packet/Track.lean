module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Bill

/-! Use one marked family for the stripped history expansion and the estimate on all later attachments. -/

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

inductive Track (x : Tower Z t H m n ℓ c) (B v : ℝ) (w : Payments) :
    ℕ → Register Site → Finset (Finset Site) → Record → Prop
  | done {R : Register Site} {D : Finset (Finset Site)} {F : Record}
      (hf : ∀ T ∈ packets H D, ‖F [] t T‖ ≤ B/4 * ∏ X ∈ T, x.cost X) :
      Track x B v w n R D F
  | step {j : ℕ} {R : Register Site} {D : Finset (Finset Site)} {F : Record} {a K : ℝ}
      (hj : j < n) (hk : 0 ≤ K) (ha : Precision.Count.constant H * exp (2-a) ≤ 1/2)
      (hw : ∀ X ∈ x.labels j, ‖weight (w j t) t X‖ * exp (a*(X.card-1:ℕ)) ≤ K)
      (hK : allowance m H * K ≤ v*(1/4)^j)
      (hf : Branch m H (x.labels j) D (x.labels (j+1)) (R.current j) (F [] t)
        (weight (w j t) t) (fun V => F [V] t))
      (more : ∀ V ∈ attached m H (x.labels j) (R.current j), V ∈ packets H D →
        Track x B v w (j+1) (advance R j m V)
          (distant (lattice H) (x.labels (j+1)) (R.current j ∪ output m V)) (follow F V)) :
      Track x B v w j R D F

def readAt (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (ℓ j : ℕ) (R : Register Site)
    (D : Finset (Finset Site)) (w : Payments) (F : Record) :=
  series m H U j (R.current j) D (bill w F j) (ℓ/4+1-j)

def nextValue (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (ℓ j : ℕ) (R : Register Site)
    (w : Payments) (F : Record) (t : ℂ) : Reading :=
  fun V => readAt m H U ℓ (j+1) (advance R j m V)
    (remainder m H U j (R.current j) V) w (follow F V) t

theorem readAt_after (hj : ℓ/4 < j) :
    readAt m H U ℓ j R D w F t = F [] t ∅ := by
  rw [readAt,Nat.sub_eq_zero_of_le (show ℓ/4+1 ≤ j by omega),series,bill]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
