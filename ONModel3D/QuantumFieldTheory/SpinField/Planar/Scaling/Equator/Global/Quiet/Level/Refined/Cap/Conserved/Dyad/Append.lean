module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Gram
import Mathlib.Tactic.Ring

/-! Recover the exact factors on both blocks of the differentiated four-point kernel. Only the inner block pays the order of the derivative under dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_pair)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ray (jet)
open Pulse (shift_zero shift_smooth label)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {m i : Fin 2}
    {k : ℕ} {x y z : Config 2 2} {p : Point 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Ray (congr_jet constant_mul)

include hc in
theorem shifted (m : Fin 2) {n : ℕ} {y : Config 2 n} (hy : Function.Injective y) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun p => Pulse.value G m n (Pulse.shift y i p)) 0 :=
  (Pulse.value_smooth hc m (show Function.Injective (Pulse.shift y i 0) by rwa [Pulse.shift_zero])).comp
    0 (shift_smooth y i).contDiffAt

include hc hb

theorem inner_term (m i : Fin 2) (k : ℕ) (ht : UnitRadius t) (hx : Good x) (hy : Outside y) :
    jet (axis 0) (axis 1) k (fun p =>
      (⟪inside G Δ m (Pulse.shift x i p),flow G Δ t (externalPair G Δ m y)⟫:ℂ)) 0 =
      ((t^(2*Δ):ℝ):ℂ) * ((t:ℂ)^k *
        Pulse.derivative G k m (Fin.append (t • x) y) (Fin.castAdd 2 i)) := by
  let F := fun p => Pulse.value G m 4 (Pulse.shift (Fin.append (t • x) y) (Fin.castAdd 2 i) p)
  let L := t • ContinuousLinearMap.id ℝ (Point 2)
  have hs : ContDiffAt ℝ ∞ F (L 0) := by
    rw [map_zero]
    exact shifted hc _ (hy.inj (hx.shrink ht.1 ht.2)) _
  have ht' := (Ray.scale_change (axis (d:=2) 0) (axis 1) t).linear k hs
  rw [map_zero] at ht'
  rw [(congr_jet _ _ _ (inner_germ hc hb m i ht hx hy)).eq_of_nhds]
  change jet (axis 0) (axis 1) k (fun z => ((t^(2*Δ):ℝ):ℂ) * F (L z)) 0 = _
  rw [constant_mul _ _ _ _ (f := fun z => F (L z)) (hs.comp 0 L.contDiff.contDiffAt)]
  exact congrArg (((t^(2*Δ):ℝ):ℂ) * ·) ht'

theorem outer_term (m i : Fin 2) (k : ℕ) (ht : UnitRadius t) (hx : Good x) (hy : Outside y) :
    jet (axis 0) (axis 1) k (fun p =>
      (⟪externalPair G Δ m (Pulse.shift y i p),flow G Δ t (inside G Δ m x)⟫:ℂ)) 0 =
      ((t^(2*Δ):ℝ):ℂ) * Pulse.derivative G k m (Fin.append (t • x) y) (Fin.natAdd 2 i) := by
  have hs := shifted hc m (hy.inj (hx.shrink ht.1 ht.2)) (Fin.natAdd 2 i)
  rw [(congr_jet _ _ _ (outer_germ hc hb m i ht hx hy)).eq_of_nhds,constant_mul _ _ _ _ hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
