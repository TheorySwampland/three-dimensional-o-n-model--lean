module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Prefix

/-! Extract the launch and its analytic prefix from the same physical continuation and common unmarked reduction. -/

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

structure Run (m : ℕ) (H : ℝ) (N ℓ : ℕ) (Z : Tilt A) (M : Finset Site) (f : Test A)
    (s B c : ℝ) where
  nonneg : 0 ≤ H
  deep : ℓ ≤ N
  C : ℝ
  small : 2*capacity H*C*s ≤ 1
  charge : exp 2 ≤ C
  budget : 2*capacity H*C*M.card ≤ B
  read : Reads Z.zone f
  sites : ℕ → Finset Site
  w : Payments
  records : Finset Site → Record
  tower : ∀ z ∈ ball (0:ℂ) s, Tower Z z H m (N+1) ℓ c
  same : ∀ z, ∀ hz : z ∈ ball (0:ℂ) s, (tower z hz).sites = sites
  regular : ∀ W ∈ starts (grid Z.zone nonneg) (seedRegister m M) Z.zone,
    ∀ z ∈ ball (0:ℂ) s, Regular m H sites 1 (root m ((seedRegister m M).current 0) W)
      (remaining Z nonneg (seedRegister m M) W) (ℓ/4) (bill w (records W) 1) z
  start : ∀ z ∈ ball (0:ℂ) s, ∀ W ∈ starts (grid Z.zone nonneg) (seedRegister m M) Z.zone,
    records W [] z = modified Z z f W
  tracked : ∀ z, ∀ hz : z ∈ ball (0:ℂ) s,
    ∀ W ∈ starts (grid Z.zone nonneg) (seedRegister m M) Z.zone,
    Track (tower z hz) B (C*‖z‖) w 1 (firstRegister (seedRegister m M) m W)
      (remaining Z nonneg (seedRegister m M) W) (records W)

variable {N : ℕ} [MeasurableSingletonClass A] (d : Run m H N ℓ Z M f s B c)

def Run.build (hb : 0 ≤ B) (a : ℕ) : Launch Z f s B c ℓ a :=
  launch d.nonneg (Nat.succ_pos N) (fun _ => rfl) d.small d.charge hb d.budget
    ((seed_count m (N+1) M).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos a))) d.read
    (continuation m d.nonneg d.sites ℓ Z (seedRegister m M) d.w d.records)
    (fun W hW z hz => (d.regular W hW z hz).analytic) d.tower
    (fun z hz W hW => (d.tracked z hz W hW).first d.nonneg
      (by have := d.deep; omega) (fun _ => rfl) (fun _ => rfl) (d.start z hz W hW) (d.same z hz))

theorem Run.prefix (hb : 0 ≤ B) (hs : 0 < s) (a k : ℕ) :
    Prefix m H d.sites (seedRegister m M) (ℓ/4) k (d.build hb a)
      (fun W => bill d.w (d.records W) 1) := by
  have hz : (0:ℂ) ∈ ball 0 s := mem_ball_self hs
  refine ⟨d.nonneg,?_,rfl,rfl,fun W hW => d.regular W (mem_filter.mp hW).1 0 hz,
    fun _ _ => Filter.EventuallyEq.rfl⟩
  rw [← d.same 0 hz]
  exact (d.tower 0 hz).start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
