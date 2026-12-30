module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
import Mathlib.Tactic.Positivity

/-! Decompose a translation into steps in the unit box by moving
all three coordinates at once. All intermediate sites stay in the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Tier (Slim lo)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
    {X Y Z : Hilbert p} {k m n N : ℕ} {d D c C M : ℝ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Restart.Layer (translate_add translate_zero)
open StatisticalMechanics

def along (v : Site) (i : ℕ) : Site := fun j => max (-(i:ℤ)) (min (v j) i)

theorem along_zero (v : Site) : along v 0 = 0 := by
  funext j
  simp only [along,Pi.zero_apply]
  omega

theorem along_end {v : Site} (hv : v ∈ box N) : along v N = v := by
  funext j
  have h := (box_mem_iff _ _).mp hv j
  unfold along
  omega

theorem along_inside (v : Site) {i : ℕ} (hi : i < N) : along v i ∈ box N := by
  refine (box_mem_iff _ _).mpr fun j => ?_
  unfold along
  omega

def direction (v : Site) (i : ℕ) : ↥(box 1) :=
  ⟨along v (i+1) - along v i,by
    refine (box_mem_iff _ _).mpr fun j => ?_
    rw [Pi.sub_apply]
    simp only [along]
    omega⟩

def flow (hh : Homogeneous p) (B : ↥(box 1) → Hilbert p) :=
  ∑ u, (translate hh u.val (B u) - B u)

def partPath (hh : Homogeneous p) (N : ℕ) (v : Site) (X : Hilbert p)
    (u : ↥(box 1)) := ∑ i ∈ range N with direction v i = u, translate hh (along v i) X

omit [Fintype A] [MeasurableSingletonClass A] in
theorem path_eq (hh : Homogeneous p) {v : Site} (hv : v ∈ box N) (X : Hilbert p) :
    translate hh v X - X = flow hh (partPath hh N v X) := by
  have he (i : ℕ) : translate hh (direction v i).val (translate hh (along v i) X) =
      translate hh (along v (i+1)) X := by
    rw [← ContinuousLinearMap.comp_apply,← Meet.Restart.Layer.translate_add hh]
    simp only [direction,sub_add_cancel]
  have ht := sum_range_sub (fun i => translate hh (along v i) X) N
  rw [along_end hv,along_zero,Meet.Restart.Layer.translate_zero hh,ContinuousLinearMap.id_apply] at ht
  rw [← ht,flow,← sum_fiberwise (range N) (direction v)]
  refine sum_congr rfl fun u _ => ?_
  rw [partPath,map_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← (mem_filter.mp hi).2,he]

theorem partPath_slim {v : Site} (hh : Homogeneous p) (hk : 2 ≤ k) (hd : 0 < d)
    (hx : Slim hp k d D X) (u : ↥(box 1)) (N : ℕ) :
    Slim hp k d (N*(2*(1-exp (-d))⁻¹*exp (d*N)*D)) (partPath hh N v X u) := by
  let I := (range N).filter (fun i => direction v i = u)
  have he := Slim.sum (show 1 ≤ k by omega) I
    (fun i hi => hx.translate hh hk hd (along_inside v (mem_range.mp (mem_filter.mp hi).1)))
  refine he.mono le_rfl ?_
  rw [sum_const,nsmul_eq_mul]
  have hD := hx.nonneg
  have he' : 0 ≤ 1-exp (-d) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le ..).trans_eq (card_range _)))
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
