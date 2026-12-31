module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Rotate.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Shape
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power
import Mathlib.Tactic.Linarith

/-! At dimension three the rotated insertion and the signed template have identical projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Rotate

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Mobius renaming Table → PolynomialTable
open Selection.Network.Eliminate.Origin.Cap
open Equator.Rigid (normalizedKernel)
open Thermal.Infrared.Energy (cut cut_frame)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    (K : Column g) (ρ : CubeAction)

open Planar.Stress.Insertion.Radial (spatial_state)
open Planar.Stress (magneticExtension)

private theorem turned_state {Z : PolynomialTable} (hZ : Z ∈ Clean (Inner 0 1)) :
    Selection.Network.Mobius.Table.state (normalizedKernel g.Q) K.Δ (turn ρ Z) =
      Planar.Stress.Insertion.Radial.spatial (magneticExtension (normalizedKernel g.Q))
        K.Δ (cubeMatrix ρ.1 ρ.2) (Selection.Network.Mobius.Table.state (normalizedKernel g.Q) K.Δ Z) := by
  let L := normalizedKernel g.Q
  have ho := Chain.cube_ortho ρ.1 ρ.2
  refine clean_induction (p := fun Z => Selection.Network.Mobius.Table.state L K.Δ (turn ρ Z) =
    Planar.Stress.Insertion.Radial.spatial (magneticExtension L) K.Δ (cubeMatrix ρ.1 ρ.2)
      (Selection.Network.Mobius.Table.state L K.Δ Z))
    hZ (fun w hw hi => ?_) ?_ (fun S T hS hT => ?_) (fun a T hT => ?_)
  · let l : Fin w.card → Fin 2 := fun k => (w.equivFin.symm k).val.1
    let x : Fin w.card → Point 2 := fun k => (w.equivFin.symm k).val.2
    have hx : Planar.Stress.Insertion.Radial.Good x := good_points hw hi w.equivFin.symm
    have he : Selection.Network.Mobius.Table.word w = monic l x := by
      rw [Selection.Network.Mobius.Table.word,monic]
      exact (Finset.prod_coe_sort w (fun v => (MvPolynomial.X v : PolynomialTable))).symm.trans
        (Fintype.prod_equiv w.equivFin.symm _ _ fun _ => rfl).symm
    rw [he,turn,push_monic,Finset.prod_const_one,one_smul,Traction.state_monic K.system l hx,
      Traction.state_monic K.system l (hx.spatial ho),spatial_state K.system.geometry.conformal ho l hx]
  · simp only [map_zero]
  · simp only [map_add,hS,hT]
  · simp only [map_smul,hT]

def difference (i j : Fin 3) :=
  turn ρ (K.table (ρ.1 i) (ρ.1 j)) - coefficient ρ i j • K.table i j

theorem difference_clean (i j : Fin 3) : difference K ρ i j ∈ Clean (Inner 0 unit) :=
  Submodule.sub_mem _ (clean ρ (Traction.template_clean K.templates _ _))
    (Submodule.smul_mem _ _ (Traction.template_clean K.templates i j))

theorem low (i j : Fin 3) :
    cut K.system.geometry.conformal K.system.geometry.bounded 3
      (Selection.Network.Mobius.Table.state (normalizedKernel g.Q) K.Δ (difference K ρ i j)) = 0 := by
  have h : K.table (ρ.1 i) (ρ.1 j) ∈ Clean (Inner 0 1) :=
    clean_mono (inner_mono (by unfold unit; norm_num)) (K.templates.clean _ _)
  have ho := Chain.cube_ortho ρ.1 ρ.2
  rw [difference,map_sub,map_smul,turned_state K ρ h,map_sub,map_smul,cut_frame _ _ _ ho,
    K.templates.low,K.spin.turn _ ho,on_vector,K.templates.low,sub_self]

theorem base : Traction.View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ 1 0 := by
  have hf := (Equator.Orbit.fixed_iff_scales hν g.raw g.probe g.cluster).mpr ⟨K.Δ,K.scales⟩
  have hd := (Equator.Law.dimension_coarse hν g.raw g.probe ⟨g.cluster,hf⟩).1
  rw [Equator.Law.dimension_eq hν g.raw g.probe g.cluster K.scales] at hd
  refine ⟨g.raw,g.probe,hf,g.cluster,K.scales,by linarith only [hd],one_pos,K.stress,K.templates,⟨?_⟩⟩
  intro B _
  refine ⟨1,le_rfl,?_⟩
  intro n v q C Z h _ hc
  simp only [LinearMap.zero_apply,abs_zero,one_pow,one_mul]
  exact Finset.prod_nonneg fun i _ => (hc i).nonneg g.cluster (h.size i).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Rotate
end
