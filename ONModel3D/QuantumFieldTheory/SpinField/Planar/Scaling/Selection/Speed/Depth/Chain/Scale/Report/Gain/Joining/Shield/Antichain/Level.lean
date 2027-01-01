module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Box

/-! The exact reverse tower of complete parent cells contains every live level. This identifies the actual experiment domains with those used for the corrected circuit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}

open Precision.Circuit (boxes child_mem_iff)
open Experiment.Layout (mem_upper forest mem_tiers)
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Translation (Tilt)
variable {n N k R : ℕ} [MeasurableSpace B] {T : Tilt (Word B m)}

theorem daughter_mem (hj : j < N) (y : ↥(boxes m N k (j+1))) (d : ↥(box m)) :
    child m y.val d ∈ boxes m N k j := by
  rw [child_mem_iff hj,mem_tile.mp (child_mem m y.val d)]
  exact y.property

theorem upper_box (m k : ℕ) (hj : j < N) :
    Experiment.Layout.upper m (boxes m N k j) = boxes m N k (j+1) := by
  ext y
  rw [mem_upper]
  constructor
  · intro h
    have hy := h (History.origin m)
    rwa [child_mem_iff hj,mem_tile.mp (child_mem m y _)] at hy
  exact fun hy => daughter_mem hj ⟨y,hy⟩

theorem tier_box (m k : ℕ) (hj : j ≤ N) :
    (Experiment.Layout.upper m)^[j] (boxes m N k 0) = boxes m N k j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih (Nat.le_of_succ_le hj),upper_box m k hj]

variable {S : Finset (charts T R n).Index}

omit [Fintype B] in
theorem levels_in (ht : T.zone = box R) (hr : R = Experiment.reach m N k)
    (hj : j ≤ N) : CoversLayer S j (boxes m N k j) := by
  intro i hi
  have hz : i.val.2 ∈ (Experiment.Layout.upper m)^[j] (T.zone ∪ box R) := by
    rw [← (mem_filter.mp hi).2]
    exact (mem_tiers.mp i.property).2
  have he : T.zone ∪ box R = boxes m N k 0 := by rw [ht,union_self,hr]; rfl
  rwa [he,tier_box m k hj] at hz

omit [Fintype B] in
theorem levels_bound (S : Finset (charts T R n).Index) (i : ↥(charts T R n).nodes)
    (_hi : i ∈ live S) : i.val.1 ≤ n := (mem_tiers.mp i.property).1

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
