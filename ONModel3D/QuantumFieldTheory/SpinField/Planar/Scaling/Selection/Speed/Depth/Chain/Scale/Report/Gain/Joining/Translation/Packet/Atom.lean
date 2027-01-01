module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Preserve

/-! On a separated support, extracting one power from each original factor is exact at every complex parameter. -/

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

open Vacuum (average)
open Attach (choice)

def bare (Z : Tilt A) (t : ℂ) (D : Finset (Finset Site)) :=
  average Z (choice Z t (support D))

def rawMarked (Z : Tilt A) (f : Test A) (W : Finset Site) (t : ℂ) (D : Finset (Finset Site)) :=
  average Z ((Attach.marked Z f * choice Z t W) * choice Z t (support D))

omit [Fintype A] [Nonempty A] in
theorem stripped (Z : Tilt A) (t : ℂ) (h : Acceleration.Register.Packet H D) :
    (∏ i ∈ support D, Vacuum.initial Z t i) = t ^ size D • choice Z t (support D) := by
  rw [← h.support_card,choice]
  funext y
  rw [Finset.prod_apply,Pi.smul_apply,Finset.prod_apply,smul_eq_mul]
  simp only [Attach.times,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const]

omit [Nonempty A] in
theorem bare_exact (Z : Tilt A) (t : ℂ) (H : ℝ) :
    RepresentsPacket t H (unmarked Z t) (bare Z t) := by
  intro D h
  rw [unmarked,stripped Z t h,map_smul,restore,bare,smul_eq_mul]

theorem marked_exact (Z : Tilt A) (f : Test A) (W : Finset Site) (t : ℂ) (H : ℝ) :
    RepresentsPacket t H (modified Z t f W) (rawMarked Z f W t) := by
  intro D h
  rw [modified,stripped Z t h,mul_smul_comm,map_smul,restore,rawMarked,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
