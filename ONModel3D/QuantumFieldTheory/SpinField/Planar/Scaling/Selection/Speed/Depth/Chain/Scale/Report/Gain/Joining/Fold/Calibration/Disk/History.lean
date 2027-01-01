module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Packet
import Mathlib.Tactic.Ring

/-! Rewrite a short magnetic history using entries with all their original powers of the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def childSum (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (z : Reading)
    (v : Marked) : Reading := fun T =>
  ∑ w : Draw.Choice m H S T, (Draw.cost w:ℂ) * mask D z (v.1 ∪ Draw.assemble w)

def sectionSum (m : ℕ) (H : ℝ) (U : ℕ → Finset Site)
    (j : ℕ) (M : Finset Site) (D : Finset (Finset Site)) (z : Reading) : ℕ → ℂ
  | 0 => z ∅
  | n+1 => ∑ v ∈ branches m H (labels H U (j+1)) M,
      (Draw.price v.1:ℂ) * sectionSum m H U (j+1) (nextMark m M v)
        (remainder m H U (j+1) M v) (childSum m H (labels H U (j+1)) D z v) n

def Restored (H : ℝ) (D : Finset (Finset Site)) (α t : ℂ) (z b : Reading) :=
  ∀ T ∈ packets H D, z T = α * t^size T * b T

theorem Restored.masked (h : Restored H D α t z b) (hv : Acceleration.Register.Packet H V) :
    mask D z V = α * t^size V * mask D b V := by
  by_cases he : V ⊆ D
  · simpa only [mask,ite_eq_left he] using h V (mem_packets.mpr ⟨he,hv⟩)
  simp [mask,he]

theorem Restored.child (h : Restored H D α t z b) (g : Geometry m H r u δ)
    (hv : v ∈ branches m H S M) :
    Restored H (distant (lattice H) P (M ∪ Draw.output m v.2))
      (α*t^size v.1) t (childSum m H S D z v) (Direct.child m H S D t b v) := by
  intro T ht
  rw [childSum,Direct.child,Average.pass,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [h.masked (assembled g (branch hv) ht w)]
  have he := Average.choice_degree g (branch hv) ht w
  rw [show t^size (v.1 ∪ Draw.assemble w) =
    t^(size v.1 + size T)*t^(size (v.1 ∪ Draw.assemble w) - (size v.1+size T)) by
      rw [← pow_add,Nat.add_sub_of_le he],pow_add]
  ring

theorem Restored.value (h : Restored H D α t z b)
    (g : Geometry m H r u δ) (U : ℕ → Finset Site) (M : Finset Site) (j n : ℕ) :
    sectionSum m H U j M D z n = α * Direct.short m H U t j M D b n := by
  induction n generalizing j M D z b α with
  | zero =>
    rw [sectionSum,Direct.short]
    simpa [size] using h ∅ (Packet.empty_packet ..)
  | succ n ih =>
    rw [sectionSum,Direct.short,mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [remainder,ih (h.child (P := labels H U (j+1+1)) g hv)]
    rw [Direct.descend,mul_left_comm α,mul_assoc α]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
