module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.High
import Mathlib.Tactic.FinCases

/-! Time reflection acts on a table by moving its marked points. On the
radial space this is the orthogonal frame action. Its low part therefore
has the sign of the time column of a tensor of spin two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (Templates SpinTwo scaled scaled_ball seed_compare)
open Selection.Letter.Packet.Field.Radial (System)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Critical.Interaction (Scales)
open Selection.Network.Mobius (Inner)
open Selection.Network.Eliminate.Origin.Cap.Traction (mirror)
open Thermal.Infrared.Energy (cut cut_frame)
open Planar.Stress.Insertion.Radial (spatial_state)
open scoped Matrix
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

theorem mirror_orth : mirror.transpose * mirror = 1 := (Traction.remote 1 one_pos).orth

theorem mirror_twice (x : Location) : mirror *ᵥ (mirror *ᵥ x) = x := by
  have h : mirror * mirror = 1 := by
    simpa only [mirror,Matrix.diagonal_transpose] using mirror_orth
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

/-- Move all marks by time reflection. -/
def reflected : Table →ₐ[ℝ] Table := push mirror.mulVec fun _ => 1

theorem reflected_clean {r : ℝ} {Z : Table} (hZ : Z ∈ Clean (Inner 0 r)) :
    reflected Z ∈ Clean (Inner 0 r) := by
  have hi : Function.Injective mirror.mulVec := (show Function.Involutive mirror.mulVec from mirror_twice).injective
  refine clean_mono ?_ (clean_push (fun _ => 1) hi.injOn hZ)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨fun h => hx.1 (hi (by rw [h,Matrix.mulVec_zero])),?_⟩
  have h := hx.2
  rw [sub_zero] at h
  rw [sub_zero,Planar.Stress.Geometry.radius_mulVec mirror_orth]
  exact h

theorem reflected_scaled (Δ e : ℝ) (Z : Table) :
    reflected (scaled Δ e Z) = scaled Δ e (reflected Z) := by
  simp only [scaled,map_smul,stretch,reflected,push_push]
  have h : mirror.mulVec ∘ (fun x : Location => e • x) = (fun x => e • x) ∘ mirror.mulVec :=
    funext fun x => Matrix.mulVec_smul _ _ _
  rw [h]
  simp only [one_mul,mul_one]

/-- Sign of the component with indices k and zero. -/
def wickSign (k : Fin 3) : ℝ := if k = 0 then 1 else -1

namespace Column

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (X : Column g)

private theorem reflected_state {Z : Table} (hZ : Z ∈ Clean (Inner 0 1)) :
    Table.state (normalizedKernel g.Q) X.Δ (reflected Z) =
      Planar.Stress.Insertion.Radial.spatial (magneticExtension (normalizedKernel g.Q)) X.Δ mirror
        (Table.state (normalizedKernel g.Q) X.Δ Z) := by
  let K := normalizedKernel g.Q
  refine clean_induction (p := fun Z => Table.state K X.Δ (reflected Z) =
    Planar.Stress.Insertion.Radial.spatial (magneticExtension K) X.Δ mirror (Table.state K X.Δ Z))
    hZ (fun w hw hi => ?_) ?_ (fun S T hS hT => ?_) (fun a T hT => ?_)
  · let l : Fin w.card → Fin 2 := fun k => (w.equivFin.symm k).val.1
    let x : Fin w.card → Location := fun k => (w.equivFin.symm k).val.2
    have hx : Planar.Stress.Insertion.Radial.Good x := good_points hw hi w.equivFin.symm
    have he : Table.word w = monic l x := by
      rw [Table.word,monic]
      exact (Finset.prod_coe_sort w (fun v => (MvPolynomial.X v : Table))).symm.trans
        (Fintype.prod_equiv w.equivFin.symm _ _ fun _ => rfl).symm
    rw [he,reflected,push_monic,Finset.prod_const_one,one_smul,Traction.state_monic X.system l hx,
      Traction.state_monic X.system l (hx.spatial mirror_orth),
      spatial_state X.system.geometry.conformal mirror_orth l hx]
  · simp only [map_zero]
  · simp only [map_add,hS,hT]
  · simp only [map_smul,hT]

theorem reflected_low (k : Fin 3) :
    cut X.system.geometry.conformal X.system.geometry.bounded 3
      (Table.state (normalizedKernel g.Q) X.Δ
        (reflected (X.table k 0) - wickSign k • X.table k 0)) = 0 := by
  have h₁ : X.table k 0 ∈ Clean (Inner 0 1) :=
    clean_mono (inner_mono (by unfold unit; norm_num)) (X.table_clean k)
  rw [map_sub,map_smul,X.reflected_state h₁,map_sub,map_smul,
    cut_frame _ _ _ mirror_orth,X.templates.low,X.spin.turn _ mirror_orth]
  simp only [Parity.rotate,mirror,Matrix.diagonal_apply,ite_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  fin_cases k <;> simp [wickSign]

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
