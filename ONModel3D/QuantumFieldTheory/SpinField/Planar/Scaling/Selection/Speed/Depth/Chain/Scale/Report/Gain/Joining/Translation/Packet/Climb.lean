module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Vacuum

/-! The exact finite unmarked recursion from the field table, with no prescribed transfer identity. -/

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

def climb (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (Z : Tilt A) (t : ℂ) : ℕ → Reading
  | 0 => bare Z t
  | i+1 => collapse m H (labels H U (i+1)) t (climb m H U Z t i)

def vacuumAt (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (Z : Tilt A) (t : ℂ) (j : ℕ) :=
  if j ≤ 1 then unmarked Z t else restore t (climb m H U Z t (j-1))

omit [Nonempty A] in
theorem vacuum_transfer (g : Geometry m H r u δ) (hj : 1 ≤ j) :
    Transfer m H (labels H U j) (labels H U (j+1))
      (vacuumAt m H U Z t j) (vacuumAt m H U Z t (j+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 j,vacuumAt,vacuumAt,ite_eq_right (show ¬ j+1+1 ≤ 1 by omega),Nat.add_sub_cancel (j+1) 1,climb]
  have hc : ∀ X ∈ labels H U (j+1), Connected H X :=
    fun _ => piece_connected g.positive.le
  split
  · obtain rfl : j = 0 := by omega
    exact (bare_exact Z t H).transfer g hc
  rw [Nat.add_sub_cancel]
  exact collapse_transfer hc

theorem vacuum_empty [MeasurableSingletonClass A] (g : Geometry m H r u δ) (N : ℕ) :
    vacuumAt m H U Z t (N+1) ∅ = 1 := by
  induction N with
  | zero => exact unmarked_empty Z t
  | succ i ih =>
    exact (vacuum_transfer (Z := Z) (t := t) (U := U) g (Nat.succ_pos i)).empty.trans ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
