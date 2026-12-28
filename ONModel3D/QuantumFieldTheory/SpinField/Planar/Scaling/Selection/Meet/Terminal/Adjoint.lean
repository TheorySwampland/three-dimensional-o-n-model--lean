module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Report
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Pass from the private channel on its actual cell to the
full odd cube. Unused offsets may be ignored by the rule.
The adjoint identity holds on every finite output box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reference Reading Reading.Orbit MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {A : Type} [Fintype A] {r : ℕ} {K : Channel (width r) A} (hc : Mixing.Interior K)

def cell (j : ↥K.cell) : ↥(box r) := ⟨j.val,by
  rw [box_mem_iff]
  intro k
  have hj : 2 * |j.val k| < (width r : ℤ) := hc j.val j.property k
  simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hj
  have hl := neg_le_abs (j.val k)
  have hu := le_abs_self (j.val k)
  omega⟩

def rule (_ : Site) (x : Word A r) := K.rule (x ∘ cell hc)

include hc in
theorem support (N : ℕ) : K.support (box N) ⊆ box (Tree.combine N r) := by
  intro x hx
  obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  exact (Tree.grid N r (⟨i,hi⟩,cell hc ⟨j,hj⟩)).property

theorem transition {N : ℕ} (w : Word A (Tree.combine N r)) :
    Tree.transition (N := N) (rule hc) w =
      K.block (box N) (Reading.project (support hc N) w) := rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} (hk : K.push q = q)

omit [Nonempty A] in
include hk in
theorem output : Tree.Output (rule hc) q.toMeasure q.toMeasure := by
  refine Tree.Output.of_report (Eventually.of_forall fun N v => ?_)
  exact (congrArg (fun p => entries p (box N) v) hk.symm).trans (K.entries_push q (box N) v)

theorem column (S : Finset Site) (v : ↥S → A) (f : Hilbert q)
    {V : Finset Site} (hV : K.support S ⊆ V) :
    (∫ z in event S v, step hk f z ∂q.toMeasure) =
      ∑ w, (∫ x in event V w, f x ∂q.toMeasure) *
        (K.block S (Reading.project hV w)).mass v := by
  simp_rw [integral_average hk]
  have he : (source hk).average S v (step hk f) = Reverse.average K q S (source hk) v f :=
    Reverse.report (source hk) hk S v f
  rw [he,Reverse.pair S (source hk) hk (source hk)]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := Reading.project (A := A) hV)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [Reverse.joint,mul_right_comm,← (source hk).marginal hV,sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

theorem adjoint (f : Hilbert q) : Tree.Adjoint (rule hc) q.toMeasure q.toMeasure f (step hk f) :=
  Eventually.of_forall fun N v => column hk (box N) v f (support hc N)

theorem iterates (f : Hilbert q) (i : ℕ) :
    Tree.Adjoint (rule hc) q.toMeasure q.toMeasure ((step hk ^ i) f) ((step hk ^ (i+1)) f) := by
  rw [pow_succ',mul_apply_eq_comp]
  exact adjoint hc hk _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
