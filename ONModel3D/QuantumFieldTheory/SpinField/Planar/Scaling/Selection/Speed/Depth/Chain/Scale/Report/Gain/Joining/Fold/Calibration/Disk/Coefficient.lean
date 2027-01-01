module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Series

/-! Constant drawing weights commute with both analytic continuation and Taylor coefficient extraction. -/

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

structure Coefficient (t : ℂ) (i : ℕ) (f : ℂ → ℂ) (x : ℂ) : Prop where
  analytic : AnalyticAt ℂ f t
  at_zero : t = 0 → coeff f i = x

theorem Coefficient.sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {x : ι → ℂ}
    (h : ∀ j ∈ s, Coefficient t i (f j) (x j)) :
    Coefficient t i (fun z => ∑ j ∈ s, f j z) (∑ j ∈ s, x j) := by
  have ha := fun j hj => (h j hj).analytic
  refine ⟨analyticAt_fun_sum _ ha,?_⟩
  rintro rfl
  rw [show (fun z => ∑ j ∈ s, f j z) = ∑ j ∈ s, f j by simp [funext_iff],coeff_sum ha]
  exact sum_congr rfl fun j hj => (h j hj).at_zero rfl

theorem Coefficient.scale {f : ℂ → ℂ} {x : ℂ} (h : Coefficient t i f x) (a : ℂ) :
    Coefficient t i (fun z => a * f z) (a*x) := by
  refine ⟨analyticAt_const.mul h.analytic,fun he => ?_⟩
  rw [← h.at_zero he,coeff,coeff,iteratedDeriv_const_mul_field,mul_left_comm]

theorem Coefficient.zero : Coefficient t i (fun _ => 0) 0 :=
  ⟨analyticAt_const,fun _ => by simp [coeff]⟩

def Table (H : ℝ) (D : Finset (Finset Site)) (t : ℂ) (i : ℕ)
    (f : ℂ → Reading) (z : Reading) :=
  ∀ T ∈ packets H D, Coefficient t i (fun w => f w T) (z T)

variable {f : ℂ → Reading}

theorem Table.mask (h : Table H D t i f z) (hv : Acceleration.Register.Packet H V) :
    Coefficient t i (fun w => Reversal.mask D (f w) V) (Reversal.mask D z V) := by
  by_cases he : V ⊆ D
  · simp only [Reversal.mask,ite_eq_left he]
    exact h V (mem_packets.mpr ⟨he,hv⟩)
  simp only [Reversal.mask,ite_eq_right he]
  exact Coefficient.zero

theorem Table.child (h : Table H D t i f z) (g : Geometry m H r u δ)
    (hv : v ∈ branches m H S M) :
    Table H (distant (lattice H) P (M ∪ Draw.output m v.2)) t i
      (fun y => childSum m H S D (f y) v) (childSum m H S D z v) := by
  intro T ht
  unfold childSum
  exact Coefficient.sum (fun w _ => (h.mask (assembled g (branch hv) ht w)).scale _)

theorem Table.value (h : Table H D t i f z) (g : Geometry m H r u δ)
    (U : ℕ → Finset Site) (M : Finset Site) (j n : ℕ) :
    Coefficient t i (fun y => sectionSum m H U j M D (f y) n) (sectionSum m H U j M D z n) := by
  induction n generalizing j M D f z with
  | zero =>
    simp only [sectionSum]
    exact h ∅ (Packet.empty_packet ..)
  | succ n ih =>
    simp only [sectionSum]
    exact Coefficient.sum (fun v hv => (ih (h.child (P := labels H U (j+1+1)) g hv) (nextMark m M v) (j+1)).scale _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
