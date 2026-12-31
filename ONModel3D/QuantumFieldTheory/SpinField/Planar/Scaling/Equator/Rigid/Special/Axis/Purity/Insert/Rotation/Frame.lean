module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.High
import Mathlib.Tactic.FinCases

/-! Turn the lattice time direction into negative physical time. The
second tensor index is placed first in the rotated spatial frame. -/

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
open Planar.Stress (Tensor)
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


namespace Rotation

def turn (x : Location) : Location := ![-x 2,x 1,x 0]

def π : Equiv.Perm (Fin 3) := Equiv.swap 0 2

def sign (i : Fin 3) : ℝ := if i = 2 then -1 else 1

def frame : Tensor := !![0,0,-1;0,1,0;1,0,0]

theorem orth : frame.transpose * frame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,Matrix.mul_apply,Fin.sum_univ_three]

theorem apply_frame (x : Location) : frame *ᵥ x = turn x := by
  funext i
  fin_cases i <;> simp [turn,frame,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem rotate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 3 → Fin 3 → E) (i j : Fin 3) :
    Parity.rotate frame v i j = (sign i * sign j) • v (π i) (π j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Parity.rotate,frame,Fin.sum_univ_three,π,sign,Equiv.swap_apply_def]

def turned : Table →ₐ[ℝ] Table := push turn fun _ => 1

theorem turned_clean {r : ℝ} {Z : Table} (hZ : Z ∈ Clean (Inner 0 r)) :
    turned Z ∈ Clean (Inner 0 r) := by
  have hi : Function.Injective frame.mulVec := by
    intro x y h
    have hh := congrArg frame.transpose.mulVec h
    simpa only [Matrix.mulVec_mulVec,orth,Matrix.one_mulVec] using hh
  rw [turned,← show frame.mulVec = turn from funext apply_frame]
  refine clean_mono ?_ (clean_push (fun _ => 1) hi.injOn hZ)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨fun h => hx.1 (hi (by rw [h,Matrix.mulVec_zero])),?_⟩
  have h := hx.2
  rw [sub_zero] at h
  rw [sub_zero,Planar.Stress.Geometry.radius_mulVec orth]
  exact h

theorem turned_scaled (Δ e : ℝ) (Z : Table) :
    turned (Traction.scaled Δ e Z) = Traction.scaled Δ e (turned Z) := by
  rw [turned,← show frame.mulVec = turn from funext apply_frame]
  simp only [Traction.scaled,map_smul,stretch,push_push]
  have h : frame.mulVec ∘ (fun x : Location => e • x) = (fun x => e • x) ∘ frame.mulVec :=
    funext fun x => Matrix.mulVec_smul _ _ _
  rw [h]
  simp only [one_mul,mul_one]

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (X : Column g)

private theorem turned_state {Z : Table} (hZ : Z ∈ Clean (Inner 0 1)) :
    Table.state (normalizedKernel g.Q) X.Δ (turned Z) =
      Planar.Stress.Insertion.Radial.spatial (magneticExtension (normalizedKernel g.Q)) X.Δ frame
        (Table.state (normalizedKernel g.Q) X.Δ Z) := by
  let K := normalizedKernel g.Q
  refine clean_induction (p := fun Z => Table.state K X.Δ (turned Z) =
    Planar.Stress.Insertion.Radial.spatial (magneticExtension K) X.Δ frame (Table.state K X.Δ Z))
    hZ (fun w hw hi => ?_) ?_ (fun S T hS hT => ?_) (fun a T hT => ?_)
  · let l : Fin w.card → Fin 2 := fun k => (w.equivFin.symm k).val.1
    let x : Fin w.card → Location := fun k => (w.equivFin.symm k).val.2
    have hx : Planar.Stress.Insertion.Radial.Good x := good_points hw hi w.equivFin.symm
    have he : Table.word w = monic l x := by
      rw [Table.word,monic]
      exact (Finset.prod_coe_sort w (fun v => (MvPolynomial.X v : Table))).symm.trans
        (Fintype.prod_equiv w.equivFin.symm _ _ fun _ => rfl).symm
    rw [he,turned,← show frame.mulVec = turn from funext apply_frame,push_monic,Finset.prod_const_one,one_smul,Traction.state_monic X.system l hx,
      Traction.state_monic X.system l (hx.spatial orth),
      spatial_state X.system.geometry.conformal orth l hx]
  · simp only [map_zero]
  · simp only [map_add,hS,hT]
  · simp only [map_smul,hT]


theorem low (i j : Fin 3) :
    Thermal.Infrared.Energy.cut X.system.geometry.conformal X.system.geometry.bounded 3
      (Table.state (normalizedKernel g.Q) X.Δ
        (turned (X.table i j) - (sign i * sign j) • X.table (π j) (π i))) = 0 := by
  have h₁ : X.table i j ∈ Clean (Inner 0 1) :=
    clean_mono (inner_mono (by unfold unit; norm_num)) (X.templates.clean i j)
  rw [map_sub,map_smul,turned_state X h₁,map_sub,map_smul,cut_frame _ _ _ orth,
    X.templates.low,X.spin.turn _ orth,rotate,X.templates.low]
  exact sub_eq_zero.mpr (congrArg ((sign i * sign j) • ·) (X.spin.symmetric _ _))

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
