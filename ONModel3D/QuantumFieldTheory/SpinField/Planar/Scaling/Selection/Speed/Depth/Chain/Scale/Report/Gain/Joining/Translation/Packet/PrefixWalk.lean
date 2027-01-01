module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Iterated

/-! In every compared trial the launch continues with the same unpriced walk, regardless of the prices used in the terminal estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T₀ : Finset (Finset Site)}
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

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
open Attach (Launch)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {s : ℝ} {F : Test A} {x : Launch T F s b c ℓ a} {y : Launch T' F s b c ℓ a}
    {R : Register Site} {W : Finset Site} {φ ψ : Finset Site → Leaf}

variable {N i : ℕ} {E : ℝ}

def walks (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (T : Tilt A) (F : Test A) :=
  fun W => walk m H U 1 (rawMarked T F W)

theorem Measured.prefix [MeasurableSingletonClass A] {C : ℝ} {ω : ℕ → Finset Site → ℂ}
    (h : Measured m H U N T M F ω s C b c)
    (g : Geometry m H r u δ) (hl : ℓ ≤ N) (ha : ∀ z ∈ Metric.ball (0:ℂ) s, Smooth T z)
    (hb : 0 ≤ b) (hs : 0 < s) (a k : ℕ) :
    Prefix m H U (seedRegister m M) (ℓ/4) k ((h.run g hl ha).build hb a)
      (walks m H U T F) := by
  have he := (h.run g hl ha).prefix hb hs a k
  change Prefix m H U (seedRegister m M) (ℓ/4) k ((h.run g hl ha).build hb a)
    (fun W => bill (fixed ω) (family m H U (fixed ω) T F W) 1) at he
  have h₀ (i : ℕ) (z : ℂ) (X : Finset Site) : fixed ω i z X ≠ 0 := h.price.positive i X
  simp only [cancel_family h₀] at he
  exact he

omit [Fintype A] [Nonempty A] in
theorem first_reachable (g : Geometry m H r u δ) (hu : U 1 = T.zone) (W M : Finset Site) :
    Reachable m H U 1 (root m ((seedRegister m M).current 0) W)
      (remaining T g.positive.le (seedRegister m M) W) := by
  have h := first_available T g (R := seedRegister m M) rfl W
  rw [first_eq (by rfl) (by rfl)] at h
  rw [Reachable,labels,hu]
  exact h

def StartClose (m : ℕ) (H : ℝ) (N k : ℕ) (M : Finset Site) (T T' : Tilt A)
    (F : Test A) (E : ℝ) : Prop :=
  ∀ hH : 0 ≤ H, ∀ W ∈ Attach.starts (grid T.zone hH) (seedRegister m M) T.zone,
    ∀ i, i+W.card ≤ k →
    Close m H N 1 i (remaining T hH (seedRegister m M) W)
      (rawMarked T F W) (rawMarked T' F W) E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
