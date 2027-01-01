module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Sweep

/-! A pointwise charge and the same payment schedule at each step control every marked branch. -/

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

structure Tariff (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (n : ℕ)
    (w : Payments) (t : ℂ) (v : ℝ) : Prop where
  positive : ∀ j, ∀ X, w j t X ≠ 0
  atStep : ∀ j, 1 ≤ j → j < n → ∃ a K : ℝ, 0 ≤ K ∧
    Precision.Count.constant H * exp (2-a) ≤ 1/2 ∧
    (∀ X ∈ labels H U j, ‖weight (w j t) t X‖ * exp (a*(X.card-1:ℕ)) ≤ K) ∧
    allowance m H * K ≤ v*(1/4)^j

def BoundedEnd (x : Tower Z t H m n ℓ c) (B : ℝ) (j : ℕ)
    (R : Register Site) (D : Finset (Finset Site)) (F : Record) :=
  ∀ L : History, j+L.length = n → ∀ T, reaches m H x.sites j (R.current j) D T L →
    ‖F L t T‖ ≤ B/4 * ∏ X ∈ T, x.cost X

theorem BoundedEnd.more (he : BoundedEnd x B j R D F)
    (hr : R.parent j = Block.index 0 m) (hs : R.stops (j+1) = ∅)
    (hv : V ∈ attached m H (x.labels j) (R.current j)) (hp : V ∈ packets H D) :
    BoundedEnd x B (j+1) (advance R j m V)
      (remainder m H x.sites j (R.current j) V) (follow F V) := by
  intro L hl T ht
  rw [advance_eq hr hs] at ht
  exact he (V :: L) (by rw [List.length_cons]; omega) T
    (by rw [reaches]; exact ⟨mem_filter.mpr ⟨hv,hp⟩,ht⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
