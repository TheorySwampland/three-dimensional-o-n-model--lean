module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Weight
import Mathlib.Tactic.Linarith

/-! The variation of every short translate meeting the omitted sites is present in the half-sized window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}

def short (m : ℕ) (H : Layers A) : Layers A := fun j => if j ≤ m/16 then H j else 0

theorem footprint (hm : 3*m ≤ 2*n) (hr : r ≤ n/16)
    {u i : Site} (hi : i ∈ StatisticalMechanics.move u (box r)) (hh : i ∈ box m) : u ∈ box (3*n/4) := by
  refine energy_cover hm hr (translated_box_mem hh ?_)
  rw [mem_move_box,norm_sub_rev]
  exact (mem_move_box ..).mp hi

private def widen {α : Type} {s t : Finset α} (h : s ⊆ t) : ↥s ↪ ↥t where
  toFun x := ⟨x.val,h x.property⟩
  inj' := by
    intro x y e
    exact Subtype.ext (congrArg (fun z : ↥t => z.val) e)

set_option maxHeartbeats 750000 in
theorem short_diff (h : n ≤ N) (hm : 3*m ≤ 2*n) (hD : D ⊆ box m)
    (H : Layers A) {x y : Word A N} (he : read D x = read D y) :
    energy H n (Meet.Reading.project (box_subset h) x) -
      energy H n (Meet.Reading.project (box_subset h) y) =
      energy (short n H) N x - energy (short n H) N y := by
  let ι : ↥(range (n/16+1)) ↪ ↥(range (N/16+1)) :=
    widen (range_mono (by omega : n/16+1 ≤ N/16+1))
  let ι' : ↥(box (3*n/4)) ↪ ↥(box (3*N/4)) :=
    widen (box_subset (by omega : 3*n/4 ≤ 3*N/4))
  unfold energy
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine Fintype.sum_of_injective ι ι.injective _ _ (fun r hr => ?_) fun j => ?_
  · have ht : ¬ r.val ≤ n/16 :=
      fun h₀ => hr ⟨⟨r.val,mem_range.mpr (Nat.lt_succ_of_le h₀)⟩,Subtype.ext rfl⟩
    simp only [short,ite_eq_right ht,Pi.zero_apply,sub_self]
  have hj := Nat.lt_succ_iff.mp (mem_range.mp j.property)
  have hι : (ι j).val ≤ n/16 := hj
  simp only [short,ite_eq_left hι]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine Fintype.sum_of_injective ι' ι'.injective _ _ (fun u hu => ?_) fun i => rfl
  have hlu : u.val ∉ box (3*n/4) :=
    fun hu' => hu ⟨⟨u.val,hu'⟩,Subtype.ext rfl⟩
  apply sub_eq_zero.mpr
  refine congrArg (H (ι j).val) (funext fun i => ?_)
  have hw := energy_support (Nat.lt_succ_iff.mp (mem_range.mp (ι j).property)) u.property
  have ht : (atSite hw i).val ∈ StatisticalMechanics.move u.val (box (ι j).val) := (StatisticalMechanics.mem_move _ _).mpr i.property
  have ho : (atSite hw i).val ∉ D := fun hi => hlu (footprint hm hι ht (hD hi))
  exact congrFun he ⟨(atSite hw i).val,mem_sdiff.mpr ⟨(atSite hw i).property,ho⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
