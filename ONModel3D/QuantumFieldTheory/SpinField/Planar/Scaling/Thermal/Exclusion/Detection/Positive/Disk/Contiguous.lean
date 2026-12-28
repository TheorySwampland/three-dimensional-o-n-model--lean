module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Control

/-! On a lattice ultrafilter it suffices to transfer events of
vanishing mass. The cutoff is selected inside each lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Domination

variable {ι : Type*} {l : Filter ι} {Ω E : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, NormedAddCommGroup (E i)]
  {μ : ∀ i, Measure (Ω i)} {w v : ∀ i, Lp (E i) 2 (μ i)}

/-- Contiguity of the two finite measures of exterior events. -/
def Contiguous (l : Filter ι) (w v : ∀ i, Lp (E i) 2 (μ i)) : Prop :=
  ∀ s : ∀ i, Set (Ω i), (∀ i, MeasurableSet (s i)) →
    Tendsto (fun i => mass (w i) (s i)) l (𝓝 0) → Tendsto (fun i => mass (v i) (s i)) l (𝓝 0)

theorem Uniform.contiguous (hu : Uniform l w v) : Contiguous l w v := by
  intro s hs hm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := hu (ε/2) (half_pos hε)
  filter_upwards [he,hm.eventually_le_const hδ] with i hi hw
  rw [dist_zero_right,Real.norm_of_nonneg (nonneg _ _)]
  exact (hi _ (hs i) hw).trans_lt (half_lt_self hε)

variable {u : Ultrafilter ι} {N : ι → ℕ}

theorem Contiguous.uniform (hc : Contiguous (u : Filter ι) w v)
    (hn : Tendsto N (u : Filter ι) atTop) : Uniform (u : Filter ι) w v := by
  intro ε hε
  by_contra h
  let P (i : ι) (n : ℕ) := ∃ s : Set (Ω i), MeasurableSet s ∧
    mass (w i) s ≤ tolerance n ∧ ε < mass (v i) s
  have hp (n : ℕ) : ∀ᶠ i in (u : Filter ι), P i n := by
    have h' := fun he => h ⟨tolerance n,tolerance_pos n,he⟩
    filter_upwards [Ultrafilter.eventually_not.mpr h'] with i hi
    unfold P
    push Not at hi
    exact hi
  let d := fun i => Nat.findGreatest (P i) (N i)
  have hd : Tendsto d (u : Filter ι) atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hn.eventually_ge_atTop n,hp n] with i hi he
    exact Nat.le_findGreatest (P := P i) hi he
  have hg : ∀ᶠ i in (u : Filter ι), P i (d i) :=
    (hp 0).mono fun i hi => Nat.findGreatest_spec (P := P i) (Nat.zero_le _) hi
  have aux (i : ι) : ∃ s : Set (Ω i), MeasurableSet s ∧
      (P i (d i) → mass (w i) s ≤ tolerance (d i) ∧ ε < mass (v i) s) := by
    by_cases ht : P i (d i)
    · obtain ⟨s,hs,ht⟩ := ht
      exact ⟨s,hs,fun _ => ht⟩
    exact ⟨∅,MeasurableSet.empty,fun h => (ht h).elim⟩
  choose s hs ht using aux
  have hw : Tendsto (fun i => mass (w i) (s i)) (u : Filter ι) (𝓝 0) :=
    squeeze_zero' (.of_forall fun i => nonneg _ _) (hg.mono fun i hi => (ht i hi).1)
      (tolerance_zero hd)
  obtain ⟨i,hi,hi'⟩ := (hg.and ((hc s hs hw).eventually_le_const hε)).exists
  exact (ht i hi).2.not_ge hi'

variable [∀ i, InnerProductSpace ℝ (E i)]

theorem Contiguous.controls {B : ℝ} (hc : Contiguous (u : Filter ι) w v)
    (hn : Tendsto N (u : Filter ι) atTop) (hv : ∀ᶠ i in (u : Filter ι), ‖v i‖ ≤ B) :
    Controls (u : Filter ι) w v :=
  of_uniform hv (hc.uniform hn)

end Domination

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
