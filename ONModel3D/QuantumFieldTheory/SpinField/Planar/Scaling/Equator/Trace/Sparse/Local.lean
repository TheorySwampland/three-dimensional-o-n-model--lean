module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Gradient

/-! # Upper-half-space tensor readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}

abbrev axis : Normal := Normal.axis 0

/-- Finite upper-half-space readings. The support may be arbitrarily
long in the two spatial directions. -/
def Localized (X : Observable) : Prop := Local (upper 0 0) X

namespace Localized

theorem sub (hx : Localized X) (hy : Localized Y) : Localized (X - Y) :=
  Local.sub hx hy

theorem smul (hx : Localized X) (a : ℝ) : Localized (a • X) := by
  obtain ⟨hb,A,ha,hs,hd⟩ := hx
  exact ⟨hb.smul a,A,ha,hs,fun _ _ h => congrArg (a • ·) (hd h)⟩

theorem zero : Localized (0 : Observable) :=
  ⟨⟨measurable_const,0,fun _ => by simp⟩,∅,Set.finite_empty,Set.empty_subset _,fun _ _ _ => rfl⟩

theorem add (hx : Localized X) (hy : Localized Y) : Localized (X + Y) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using hx.sub (hy.smul (-1))

theorem sum {ι : Type} {s : Finset ι} {f : ι → Observable}
    (hf : ∀ i ∈ s, Localized (f i)) : Localized (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem move (hx : Localized X) {a : Site} (ha : 0 ≤ a 0) : Localized (shift a X) := by
  apply Local.pull hx (a + ·)
  intro x h
  exact add_nonneg ha h

theorem step (hx : Localized X) (i : Fin 3) :
    Localized (incr (Difference.step i) X) := by
  apply Localized.sub _ hx
  exact hx.move (by by_cases hi : 0 = i <;> simp [Difference.step,hi])

theorem side (hx : Localized X) (ν : Collision.State) :
    ∃ Y : Side ν axis 0, Y.value = X := by
  obtain ⟨A,ha,hs,hr⟩ := Local.restrict hx ν
  refine ⟨⟨X,A,ha,?_,hr⟩,rfl⟩
  intro x h
  change 0 ≤ axis.ht x
  rw [axis,Normal.axis_ht]
  exact mul_nonneg (by norm_num) (hs h)

theorem mem (hx : Localized X) (ν : Collision.State) : MemLp X 2 ν.toMeasure := by
  obtain ⟨Y,rfl⟩ := hx.side ν
  exact Y.regular.memLp

end Localized

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
