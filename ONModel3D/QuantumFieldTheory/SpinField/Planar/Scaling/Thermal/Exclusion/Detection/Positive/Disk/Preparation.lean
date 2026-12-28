module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Factors

/-! Exterior cyclicity by bounded physical preparations implies
the uniform local response estimates on every trial vector. -/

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

namespace Split

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Disk.Cone (Realizes Member)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {hd : ∀ i, 1 ≤ d i}
  {P : Fiber} {F : Frame P (u : Filter ι)} {v : ι → State}

structure Preparation (F : Frame P (u : Filter ι)) (hd : ∀ i, 1 ≤ d i) where
  op : ι → State →L[ℝ] State
  bound : ∃ B ≥ (0:ℝ), ∀ᶠ i in u, ‖op i‖ ≤ B
  outside : ∀ᶠ i in u, Outside (hd i) (op i)
  carries : Carries F (fun i x => op i x)

/-- Vacuum preparations by physical operators commuting with the
magnetic square are total in the zero-time frame. -/
def Total (F : Frame P (u : Filter ι)) (hd : ∀ i, 1 ≤ d i) : Prop :=
  Dense {x : P.E | ∃ A : Preparation F hd, Realizes F (fun i => A.op i origin) x}

theorem Total.prepares (hp : Total F hd) (hv : Member F v) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Preparation F hd, ∀ᶠ i in u, dist (A.op i origin) (v i) ≤ ε := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,⟨A,hy⟩,hxy⟩ := Metric.mem_closure_iff.mp (hp x) ε he
  have ht : Tendsto (fun i => dist (v i) (A.op i origin)) (u : Filter ι) (𝓝 (dist x y)) := by
    have ht := (hx.add (hy.scale (-1))).norm
    have hn (a : State) : (-1:ℝ) • a = -a := neg_one_smul ℝ a
    simpa only [dist_eq_norm,hn,neg_one_smul,← sub_eq_add_neg,LinearIsometry.norm_map] using ht
  exact ⟨A,(ht.eventually_le_const hxy).mono fun _ hi => (dist_comm ..).le.trans hi⟩

theorem Total.remote (hp : Total F hd) (hv : Member F v) : Remote (u : Filter ι) hd v := by
  intro ε he
  obtain ⟨A,ha⟩ := hp.prepares hv he
  obtain ⟨B,hB,hb⟩ := A.bound
  refine ⟨B,hB,?_⟩
  filter_upwards [ha,A.outside,hb] with i hi ho hi'
  exact ⟨A.op i,ho,hi',hi⟩

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
