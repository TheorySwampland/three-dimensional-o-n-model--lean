module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Gluing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Critical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! With flat gluing, each sheet gives an independent rectangular torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix

open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

private theorem flat_tile {I : Type} (D : Shape I) (j : Fin 2) (x : Cell D) :
    ((Gluing.flat D).step j x).tile = x.tile := by
  by_cases h : x.coord j + 1 < (D x.tile j).val
  · exact ((Gluing.flat D).step_inner h).1
  rw [(Gluing.flat D).step_outer (le_of_not_gt h)]
  rfl

private theorem flat_coord {I : Type} (D : Shape I) (j k : Fin 2) (x : Cell D) :
    (((Gluing.flat D).step j x).coord k : ZMod (D x.tile k).val) =
      (x.coord k : ZMod (D x.tile k).val) + (if k = j then 1 else 0) := by
  by_cases h : x.coord j + 1 < (D x.tile j).val
  · rw [((Gluing.flat D).step_inner h).2]
    by_cases e : k = j
    · subst k
      simp only [Function.update_self,ite_true,Int.cast_add,Int.cast_one]
    · simp only [Function.update_of_ne e,ite_eq_right e,add_zero]
  rw [(Gluing.flat D).step_outer (le_of_not_gt h)]
  by_cases e : k = j
  · subst k
    have hb := (x.valid j).2
    have hz : x.coord j+1 = ((D x.tile j).val : ℤ) := by omega
    simp only [Gluing.cross,ite_true,Int.cast_zero]
    rw [← Int.cast_one (R := ZMod (D x.tile j).val),← Int.cast_add,hz,Int.cast_natCast,
      ZMod.natCast_self]
  · simp only [Gluing.cross,Gluing.flat,flip,ite_eq_right e,Bool.false_eq_true,ite_false,add_zero]

private theorem flat_sheet {I : Type} (D : Shape I) (j : Fin 2) (x : Cell D) :
    (sheetEquiv D).symm ((Gluing.flat D).step j x) =
      ⟨((sheetEquiv D).symm x).1,((sheetEquiv D).symm x).2 + ![(1,0),(0,1)] j⟩ := by
  have htile := flat_tile D j x
  have hx := flat_coord D j 0 x
  have hy := flat_coord D j 1 x
  generalize (Gluing.flat D).step j x = y at htile hx hy ⊢
  obtain ⟨i,c,hc⟩ := x
  obtain ⟨k,d,hd⟩ := y
  change k = i at htile
  subst k
  change Sigma.mk (β := Sheet D) i ((d 0 : ZMod (D i 0).val),(d 1 : ZMod (D i 1).val)) =
    ⟨i,((c 0 : ZMod (D i 0).val),(c 1 : ZMod (D i 1).val)) + (![(1,0),(0,1)] j : Sheet D i)⟩
  apply congrArg (Sigma.mk i)
  fin_cases j <;> exact Prod.ext hx hy

private def flatSites {I : Type} (D : Shape I) (L : ℕ+) :
    Vertex L (Cell D) ≃ Σ i, Vertex L (Sheet D i) where
  toFun p := ⟨((sheetEquiv D).symm p.2).1,(p.1,((sheetEquiv D).symm p.2).2)⟩
  invFun p := (p.2.1,sheetEquiv D ⟨p.1,p.2.2⟩)
  left_inv p := Prod.ext rfl ((sheetEquiv D).apply_symm_apply p.2)
  right_inv := by
    rintro ⟨i,⟨t,x⟩⟩
    let v := (sheetEquiv D).symm (sheetEquiv D ⟨i,x⟩)
    change (⟨v.1,(t,v.2)⟩ : Σ i, Vertex L (Sheet D i)) = ⟨i,(t,x)⟩
    rw [show v = ⟨i,x⟩ from (sheetEquiv D).symm_apply_apply _]

private def flatEdges {I : Type} (D : Shape I) (L : ℕ+) :
    Edge L (Cell D) ≃ Σ i, Edge L (Sheet D i) where
  toFun e := ⟨(flatSites D L e.1).1,((flatSites D L e.1).2,e.2)⟩
  invFun e := ((flatSites D L).symm ⟨e.1,e.2.1⟩,e.2.2)
  left_inv e := Prod.ext ((flatSites D L).symm_apply_apply e.1) rfl
  right_inv := by
    rintro ⟨i,⟨v,j⟩⟩
    let z := flatSites D L ((flatSites D L).symm ⟨i,v⟩)
    change (⟨z.1,(z.2,j)⟩ : Σ i, Edge L (Sheet D i)) = ⟨i,(v,j)⟩
    rw [show z = ⟨i,v⟩ from (flatSites D L).apply_symm_apply _]

/-- A component with the standard coordinate shifts is the usual
rectangular torus in its Haar normalization. -/
theorem rectangular_partition (L b d : ℕ+) :
    (network (X := Flat.Section b d) L (·+(1,0)) (·+(0,1))).partition Finset.univ =
      Flat.full betaChi L b d := by
  exact tendsto_nhds_unique (Z_tendsto (X := Flat.Section b d) L (·+(1,0)) (·+(0,1)))
    ((Flat.Z_tendsto L b d).congr fun n => (Flat.trace_re n L b d).symm)

/-- The log partition of the original-coordinate network with flat
gluing is the sum of its rectangular-torus log partitions. -/
theorem flat_value_eq {I : Type} [Fintype I] [DecidableEq I] (D : Shape I) (L : ℕ+) :
    (network L ((Gluing.flat D).step 0) ((Gluing.flat D).step 1)).value Finset.univ =
      ∑ i, Real.log (Flat.full betaChi L (D i 0) (D i 1)) := by
  let F (i : I) := network (X := Sheet D i) L (·+(1,0)) (·+(0,1))
  refine (Network.value_sigma_congr _ F (flatSites D L) (flatEdges D L) (fun _ => rfl) ?_).trans ?_
  · rintro ⟨⟨t,x⟩,j⟩
    have hk (k : Fin 2) :
        flatSites D L (t,(Gluing.flat D).step k x) =
          ⟨((sheetEquiv D).symm x).1,(t,((sheetEquiv D).symm x).2+![(1,0),(0,1)] k)⟩ := by
      change Sigma.mk (β := fun i => Vertex L (Sheet D i))
        ((sheetEquiv D).symm ((Gluing.flat D).step k x)).1
        (t,((sheetEquiv D).symm ((Gluing.flat D).step k x)).2) = _
      rw [flat_sheet]
    fin_cases j
    · rfl
    · exact hk 0
    · exact hk 1
  · exact Finset.sum_congr rfl fun i _ => congrArg Real.log (rectangular_partition L (D i 0) (D i 1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix
end
