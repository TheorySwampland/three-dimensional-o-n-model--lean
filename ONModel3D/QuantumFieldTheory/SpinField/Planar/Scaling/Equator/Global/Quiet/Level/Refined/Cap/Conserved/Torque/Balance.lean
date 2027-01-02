module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Torque.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Exterior.Global
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Pair
import Mathlib.Tactic.Ring

/-! Once the constant velocity action on each leg has vanished, the two global rotational fluxes on an antipodal pair are the two centered torques. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (Slice Acts Pair velocity exterior)
open Pulse (Place label)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {m : Fin 2} {z : Config 2 1} {y : Config 2 2} {R : Tensor} {i : Fin 2}
    {V : Family (Space G Δ)} {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


def charge (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (V : Family (Space G Δ))
    (m : Fin 2) (R : Tensor) (z : Config 2 1) :=
  localCharge (Flux.kernel G Δ d V) (label m 2) (exterior z) (velocity R 0) (bell 4 0)

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include hc hb in
theorem recenter (H : Slice G Δ d V) (hf : ∀ p : Point 2, Flux.Pair G Δ d V m (fun _ => p))
    (R : Tensor) (hy : Function.Injective y) (a : Place (n := 1) y i) (ha : a.scale = 1) :
    localCharge (Flux.kernel G Δ d V) (label m 2) y (velocity R 0) a.cut =
      charge G Δ d V m R a.point := by
  have ht (u : Point 2) :
      velocity R (R.mulVec (y i)) (Flux.move a.scale (y i) u) = velocity R 0 u := by
    rw [ha,Flux.move,one_smul,velocity,velocity,Matrix.mulVec_sub,sub_add_cancel,add_zero]
  have hm := Flux.transport hc hb H (label m 2) hy a.pos (y i) (Equiv.swap 0 i) a.center ht
  rw [a.moved,show label m 2 ∘ Equiv.swap 0 i = label m 2 from rfl] at hm
  have hp := hf (R.mulVec (y i)) (label m 1) a.point a.good
  rw [Pulse.label_cons] at hp
  rw [Flux.charge_add (H.kernel_fields hc hb) _ (Flux.exterior_inj a.good)
    (interior_bell a.good),hp,add_zero] at hm
  change a.scale * charge _ _ _ _ _ _ _ = _ * localCharge _ _ _ _ a.cut at hm
  rw [ha,one_pow,Real.one_rpow,one_mul,one_mul,one_mul] at hm
  exact hm.symm

variable (s : System Q Δ)
    (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ d))
local notation "P" => Flux.rows T

include s in
theorem balance (H : Slice G₀ Δ d P) (hd : 2 ≤ d)
    (hf : ∀ p : Point 2, Flux.Pair G₀ Δ d P m (fun _ => p)) (hz : Good z)
    (hR : R.transpose = -R) :
    charge G₀ Δ d P m R z + charge G₀ Δ d P m R (reverse z) = 0 := by
  let a (i : Fin (1+1)) := (if h : i = 0 then
    (h.symm ▸ left hz : Place (n := 1) (pair z) i) else
    ((Fin.eq_one_of_ne_zero i h).symm ▸ right hz : Place (n := 1) (pair z) i))
  have he := Exterior.total s T H hd (label m 2) (distinct hz) (away hz) (Exterior.linear R)
    (Flux.smooth_velocity R 0) (Stress.Insertion.Radial.Mirror.killing_rigid hR 0)
    (fun i => (a i).captures)
  rw [Fin.sum_univ_two] at he
  have h₀ : a 0 = left hz := by simp [a]
  have h₁ : a 1 = right hz := by simp [a]
  rw [h₀,h₁] at he
  have hl := recenter s.geometry.conformal s.geometry.bounded H hf R (distinct hz) (left hz) rfl
  have hr := recenter s.geometry.conformal s.geometry.bounded H hf R (distinct hz) (right hz) rfl
  exact (congrArg₂ (· + ·) hl hr).symm.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque
end
