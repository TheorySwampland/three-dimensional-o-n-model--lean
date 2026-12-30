module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Swap
import Mathlib.MeasureTheory.Constructions.Pi

/-! The two spatial chart coordinates can be exchanged before
integrating the magnetic kernel, at any order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Transfer (swap eventSwap eventSwap_coord)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open Stress (position)
open scoped Topology

private theorem kernel_coordPerm {S : LatticeFamily} {Q : FieldLaw 2}
    (hS : IsRawField S) (hQ : Q ∈ family S) (π : Equiv.Perm (Fin 3))
    {k : ℕ} (l : Fin k → Fin 2) (x : Config 2 k) :
    Equator.Magnetic.kernel Q k l (fun j i => x j (π i)) = Equator.Magnetic.kernel Q k l x := by
  classical
  let y : Config 2 k := fun j i => x j (π i)
  have hy : Function.Injective y ↔ Function.Injective x := by
    constructor
    · intro h i j he
      exact h (congrArg (fun f : Point 2 => fun a => f (π a)) he)
    · intro h i j he
      apply h
      funext a
      simpa only [y,π.apply_symm_apply] using congrFun he (π.symm a)
  change Equator.Magnetic.kernel Q k l y = Equator.Magnetic.kernel Q k l x
  by_cases hi : Function.Injective x
  · obtain ⟨b,a,z,h⟩ := hQ
    let v (m : ℕ) : Fin k → Site := Collision.cell (a m) ∘ x
    let w (m : ℕ) : Fin k → Site := fun j => signedPermutation π (fun _ => 1) (v m j)
    have hv : Tendsto (fun m => position (a m) ∘ v m) atTop (𝓝 x) :=
      Equator.Magnetic.rounded_limit h.fine tendsto_const_nhds
    have hw : Tendsto (fun m => position (a m) ∘ w m) atTop (𝓝 y) := by
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_
      simpa only [Function.comp_apply,position,w,signedPermutation,one_mul,y] using
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv j) (π i)
    refine tendsto_nhds_unique_of_eventuallyEq
      (h.moving hS l (hy.mpr hi) hw)
      (h.moving hS l hi hv) (.of_forall fun m => ?_)
    exact congrArg ((z m).val^k * ·)
      (Transfer.spinMoment_coordPerm (Length.input (b m)).reflected.cubic π l (v m))
  · simp only [Equator.Magnetic.kernel,hi,hy.not.mpr hi,ite_false]

private theorem kernel_swap {S : LatticeFamily} {Q : FieldLaw 2}
    (hS : IsRawField S) (hQ : Q ∈ family S) {k : ℕ} (l : Fin k → Fin 2) (x : Config 2 k) :
    Equator.Magnetic.kernel Q k l (fun i => Reading.event.symm ((Reading.event (x i)).1,swap (Reading.event (x i)).2)) =
      Equator.Magnetic.kernel Q k l x := by
  change Equator.Magnetic.kernel Q k l (fun i => eventSwap (x i)) = Equator.Magnetic.kernel Q k l x
  simp_rw [show (fun i => eventSwap (x i)) = (fun i j => x i (Equiv.swap (1 : Fin 3) 2 j)) from
    funext fun i => funext (eventSwap_coord (x i))]
  exact kernel_coordPerm hS hQ (Equiv.swap 1 2) l x

theorem spatial_integral_swap {S : LatticeFamily} {Q : FieldLaw 2}
    (hS : IsRawField S) (hQ : Q ∈ family S) {k : ℕ}
    (l : Fin k → Fin 2) (y : Config 2 k) (φ : (Fin k → Plane) → ℝ) :
    (∫ x : Fin k → Plane, (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) *
      (φ (fun i => Transfer.swap (x i)) : ℂ)) =
    ∫ x : Fin k → Plane, (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) * (φ x : ℂ) := by
  let A := MeasurableEquiv.piCongrRight
    (fun _ : Fin k => Transfer.swap.toHomeomorph.toMeasurableEquiv)
  have hA : MeasurePreserving A volume volume :=
    volume_preserving_pi (fun _ => Transfer.swap_preserving)
  let F (x : Fin k → Plane) : ℂ :=
    (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) * (φ x : ℂ)
  rw [← hA.integral_comp A.measurableEmbedding F]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change _ = (Equator.Magnetic.kernel Q k l (Probe.spatialAt y (fun i => Transfer.swap (x i))) : ℂ) *
    (φ (fun i => Transfer.swap (x i)) : ℂ)
  have he : Equator.Magnetic.kernel Q k l (Probe.spatialAt y (fun i => Transfer.swap (x i))) =
      Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) := by
    change Equator.Magnetic.kernel Q k l (fun i => Reading.event.symm (y i 0,Transfer.swap (x i))) = _
    simpa only [Probe.spatialAt,Probe.points,Reading.event.apply_symm_apply] using
      kernel_swap hS hQ l (Probe.spatialAt y x)
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
