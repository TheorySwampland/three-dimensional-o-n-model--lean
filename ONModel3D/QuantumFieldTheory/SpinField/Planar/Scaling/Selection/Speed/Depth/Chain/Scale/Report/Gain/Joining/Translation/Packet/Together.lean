module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Domain

/-! A pair of actual runs has enough common room. Only fixed, reachable histories require a comparison of their terminal data. -/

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


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

open Filter
variable {N N' e h : ℕ} {Z' : Tilt A} {T : ℕ → Tilt A}
    {d : Run m H N ℓ Z M f s B c} {d' : Run m H N' ℓ Z' M f s B c}

def Together (d : Run m H N ℓ Z M f s B c) (d' : Run m H N' ℓ Z' M f s B c)
    (k e h : ℕ) : Prop :=
  Interior m N d.sites ∧ Interior m N' d'.sites ∧
  ∀ W ∈ starts (grid Z.zone d.nonneg) (seedRegister m M) Z.zone,
    ∀ j, j + W.card ≤ k →
      Match m H d.sites 1 (root m ((seedRegister m M).current 0) W)
        (remaining Z d.nonneg (seedRegister m M) W) (ℓ/4) j ℓ e h B c
        (bill d.w (d.records W) 1) (bill d'.w (d'.records W) 1)

theorem Together.paired [MeasurableSingletonClass A] (hd : Together d d' k e h)
    (g : Geometry m H r u δ) (ha : 0 ≤ B) (hs : 0 < s)
    (hv : M ⊆ Translation.window n) (hp : M.card ≤ p) (hh : options m H (p+k) k ≤ h)
    (hr : ∀ i ≥ ℓ, ∀ U : ℕ → Finset Site, Interior m i U →
      contains (U 1) (extent m H k n) ∧ Room m H (envelope m H k n) k U 1 (ℓ/4))
    (a : ℕ) :
    Launch.Paired (d.build ha a) (d'.build ha a) p k (capacity H) (e+k) h := by
  have hx := d.prefix ha hs a k
  have hz := d'.prefix ha hs a k
  obtain ⟨hT,hU⟩ := hr N d.deep _ hd.1
  obtain ⟨hT',hU'⟩ := hr N' d'.deep _ hd.2.1
  rw [hx.beginAt] at hT
  rw [hz.beginAt] at hT'
  obtain ⟨_,hB,hel⟩ := envelope_bounds g k n
  refine hx.paired hz g ha (by omega) ?_ hh ?_ hB hT hT' hU hU' ?_
  · rwa [seed_current]
  · rw [seed_current]
    exact fun x h => hel x (hv h)
  exact fun W hw => hd.2.2 W (mem_filter.mp hw).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
