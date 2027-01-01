module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Tariff

/-! Starting from the actual observation and its soluble weights, iterate the exact marked transfer over all allowed histories. -/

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

theorem Tariff.track (hw : Tariff m H x.sites n w t v)
    (hj : 1 ≤ j) (hj' : j ≤ n) (hr : ∀ i, R.parent i = Block.index 0 m)
    (hs : ∀ i, R.stops (i+1) = ∅) (hq : RepresentsPacket t H (q t) (b t))
    (he : BoundedEnd x B j R D (sweep m H x.sites w j b q)) :
    Track x B v w j R D (sweep m H x.sites w j b q) := by
  induction hj' using Nat.decreasingInduction generalizing b q D R with
  | self =>
    exact .done (fun T ht => he [] (by simp) T (by rw [reaches]; exact ht))
  | of_succ i hi ih =>
    obtain ⟨a,K,hK,ha,hk,hb⟩ := hw.atStep i hj hi
    refine .step hi hK ha hk hb ?_ ?_
    · have ht := hq.branch (D := D) (M := R.current i) (P := x.labels (i+1))
        x.geometry (x.connected i) (hw.positive i)
      simpa only [sweep,step] using! ht
    intro V hv hp
    have hl := he.more (hr i) (hs i) hv hp
    rw [sweep_follow] at hl ⊢
    exact ih (Nat.le_succ_of_le hj) hr hs (fun _ _ => rfl) hl

theorem Tariff.first (hH : 0 ≤ H) (hw : Tariff m H x.sites n w t v)
    (hb : markedBound m H x.sites w Z f W M hH (n-1) t B x.cost) :
    Track x B v w 1 (firstRegister (seedRegister m M) m W)
      (remaining Z hH (seedRegister m M) W) (family m H x.sites w Z f W) := by
  refine hw.track le_rfl x.live (fun _ => rfl) (fun _ => rfl)
    (marked_exact Z f W t H) ?_
  intro L hL T ht
  rw [first_eq (by rfl) (by rfl),seed_current] at ht
  exact hb L (by omega) T ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
