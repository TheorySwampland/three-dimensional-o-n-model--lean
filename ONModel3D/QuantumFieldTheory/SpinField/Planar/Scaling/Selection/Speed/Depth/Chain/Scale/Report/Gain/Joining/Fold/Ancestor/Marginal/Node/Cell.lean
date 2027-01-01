module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Mask


/-! Flatten a finite fine potential exactly, including the partially retained blocks along its faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Node

open Finset Reference
open Recovery.Layer.Band.Tree (combine grid child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open scoped Classical

variable {A : Type} {m N n d : ℕ}

def tick (H : Layers A) (n : ℕ) (x : Word A n) (v : Site) : ℝ :=
  if h : v ∈ box (3*n/4) then
    partialWord H (n/16) (crop (energy_support le_rfl h) x)
  else 0

theorem tick_mem (H : Layers A) (x : Word A n) {v : Site} (hv : v ∈ box (3*n/4)) :
    tick H n x v = partialWord H (n/16) (crop (energy_support le_rfl hv) x) :=
  dite_eq_left hv

theorem tick_sum (H : Layers A) (n : ℕ) (x : Word A n) :
    energy H n x = ∑ v ∈ box (3*n/4), tick H n x v := by
  rw [energy,sum_comm,← sum_coe_sort (box (3*n/4))]
  refine sum_congr rfl fun v _ => ?_
  rw [tick_mem _ _ v.property]
  rfl

def sprout (m N : ℕ) (z : Site) (H : Layers A) (x : Word A (combine N m)) :=
  ∑ i : ↥(box m), tick H (combine N m) x (child m z i)

theorem sprout_sum (H : Layers A) (m N : ℕ) :
    energy H (combine N m) =
      ∑ z : ↥(box N), sprout m N z.val H := by
  funext x
  rw [tick_sum,Finset.sum_apply]
  calc
    _ = ∑ v ∈ box (combine N m), tick H (combine N m) x v :=
      sum_subset (Critical.Cut.box_subset (by omega : 3*combine N m/4 ≤ combine N m))
        (fun _ _ h => dite_eq_right h)
    _ = _ := by
      rw [← sum_coe_sort (box (combine N m)),← Equiv.sum_comp (grid N m),Fintype.sum_prod_type]
      rfl

def active (m N : ℕ) (z : Site) : Finset ↥(box m) :=
  Finset.univ.filter (fun i => child m z i ∈ Update.Ring.full m N)

theorem mem_active {z : Site} {i : ↥(box m)} :
    i ∈ active m N z ↔ child m z i ∈ Update.Ring.full m N := by
  simp only [active,mem_filter,mem_univ,true_and]

theorem sprout_active (H : Layers A) (m N : ℕ) (z : Site) (x : Word A (combine N m)) :
    sprout m N z H x = ∑ i ∈ active m N z, tick H (combine N m) x (child m z i) := by
  refine Eq.symm (sum_subset (subset_univ _) fun i _ h => ?_)
  exact dite_eq_right (mt mem_active.mpr h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Node
end
