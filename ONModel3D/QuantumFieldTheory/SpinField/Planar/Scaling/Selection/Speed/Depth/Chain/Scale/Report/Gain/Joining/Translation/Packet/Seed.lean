module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Recorded

/-! Register the actual observed sites at layer zero and carry only their ancestors through the higher layers. -/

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

def seedRegister (m : ℕ) (M : Finset Site) : Register Site where
  stops i := if i = 0 then M else ∅
  old i := match i with
    | 0 => ∅
    | l+1 => (fun W : Finset Site => W.image (Block.index 0 m))^[l+1] M
  added _ := ∅
  parent _ := Block.index 0 m
  empty := rfl
  step i := by
    cases i with
    | zero =>
      ext x
      simp [mem_union,mem_image]
    | succ l =>
      simp only [Nat.succ_ne_zero,ite_false,union_empty]
      rw [Function.iterate_succ_apply']
      ext x
      simp only [mem_image]

theorem seed_current (m : ℕ) (M : Finset Site) : (seedRegister m M).current 0 = M := by
  ext x
  simp [Register.current,seedRegister,mem_union]

theorem seed_count (m n : ℕ) (M : Finset Site) :
    ∑ i ∈ range n, ((seedRegister m M).stops i).card ≤ M.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    cases n with
    | zero => simp [seedRegister]
    | succ j => simpa [seedRegister] using ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
