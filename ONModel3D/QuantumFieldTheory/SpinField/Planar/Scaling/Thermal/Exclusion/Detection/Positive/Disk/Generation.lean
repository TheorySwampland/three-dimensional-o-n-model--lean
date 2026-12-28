module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Signal

/-! Separation by individual interior and exterior event pairs
implies angular generation, uniformly in the moving rim. -/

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

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask)
open Disk.Cone (Realizes Member Separates)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {P : Fiber} {F : Frame P (u : Filter ι)}

open Disk.Cone (Tests Reads)
open CenterPlane (observed)
open Cross.Plane (value)
open Split (Total)

variable [CompleteSpace P.E] {R : (ι → State) → P.E → Prop}
  {e : ∀ i, Rectangle (d i)} {o x y : P.E}

theorem Recorded.magnetic (hr : Recorded R u o e y)
    (ht : Tests F R) (ho : R (fun _ => origin) o) (hp : Total F hd) (S : ∀ i, Mask (d i)) :
    Magnetic F (fun i => Bin.splitEvent (S i) (e i).inner_event) := by
  obtain ⟨x,hx⟩ := hr.1
  have hv := hx.realizes (fun i => (e i).inner_observed) ht ho
  have h₀ : Member F (fun i => (Bin.splitEvent (S i) (e i).inner_event).gate 0 origin) := by
    simp only [← restrict_cell]
    exact ⟨x,hv⟩
  refine hp.magnetic fun j => ?_
  fin_cases j
  · exact h₀
  change Member F (fun i => (Bin.splitEvent (S i) (e i).inner_event).gate 1 origin)
  simp only [Bin.partition]
  have h₁ : Member F (fun _ => origin) := ⟨_,ht.realizes _ _ ho⟩
  have ha (x : State) : (-1:ℝ) • x = -x := neg_one_smul ℝ x
  simpa only [ha,← sub_eq_add_neg] using h₁.add (h₀.scale (-1))

theorem Recorded.mem (hr : Recorded R u o e y)
    (ht : Tests F R) (ho : R (fun _ => origin) o) (hp : Total F hd) (S : ∀ i, Mask (d i)) :
    y ∈ angular F S := by
  refine ⟨_,hr.2.realizes (fun i => (e i).both_observed) ht ho,?_⟩
  intro ε hε
  refine ⟨2,_,hr.magnetic ht ho hp S,.of_forall fun i => ?_⟩
  let b := Bin.splitEvent (S i) (e i).inner_event
  obtain ⟨U,hU⟩ := approximate_part (e i).outer_event (b.gate 0 origin) hε
  refine ⟨Bin.selected U,?_⟩
  rw [Bin.select]
  change dist (restrict (e i).both_observed origin) _ ≤ _
  rw [(e i).factor (S i)]
  exact hU

theorem Separating.generates (hs : Separating R u o d)
    (ht : Tests F R) (ho : R (fun _ => origin) o) (hp : Total F hd) (S : ∀ i, Mask (d i)) :
    Generates F S := by
  change Dense (angular F S : Set P.E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun z hz => ?_
  rw [Submodule.mem_bot]
  exact hs z fun e y hy => hz y (hy.mem ht ho hp S)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
