module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Identity
import Mathlib.Tactic.Ring

/-! Moving the inner pair by a common radial dilation gives the exact four-point Gram pairing. The two exterior and two interior displacements use separate scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_pair)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ray (read jet)
open Pulse (shift_zero shift_smooth label)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {m i : Fin 2}
    {k : ℕ} {x y z : Config 2 2} {p : Point 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


theorem labels (m : Fin 2) : Fin.append (label m 2) (label m 2) = label m 4 := by
  funext i
  cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,label]

theorem shift_inner (x y : Config 2 2) (i : Fin 2) (t : ℝ) (p : Point 2) :
    Fin.append (t • Pulse.shift x i p) y =
      Pulse.shift (Fin.append (t • x) y) (Fin.castAdd 2 i) (t • p) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    simp only [Pulse.shift,Fin.append_left,Pi.smul_apply,Pi.add_apply,Pi.single_apply,
      smul_add,smul_ite,smul_zero,Fin.castAdd_inj]
  | right j =>
    have he : Fin.natAdd 2 j ≠ Fin.castAdd 2 i := by
      intro h
      have ht := congrArg Fin.val h
      simp only [Fin.val_natAdd,Fin.val_castAdd] at ht
      omega
    simp only [Pulse.shift,Pi.add_apply,Pi.single_eq_of_ne he,add_zero,Fin.append_right]

theorem shift_outer (x y : Config 2 2) (i : Fin 2) (p : Point 2) :
    Fin.append x (Pulse.shift y i p) =
      Pulse.shift (Fin.append x y) (Fin.natAdd 2 i) p := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    have he : Fin.castAdd 2 j ≠ Fin.natAdd 2 i := by
      intro h
      have ht := congrArg Fin.val h
      simp only [Fin.val_natAdd,Fin.val_castAdd] at ht
      omega
    simp only [Pulse.shift,Pi.add_apply,Pi.single_eq_of_ne he,add_zero,Fin.append_left]
  | right j =>
    have he : Fin.natAdd 2 j = Fin.natAdd 2 i ↔ j = i := by
      simp only [Fin.ext_iff,Fin.val_natAdd,Nat.add_left_cancel_iff]
    simp only [Pulse.shift,Fin.append_right,Pi.add_apply,Pi.single_apply,he]

include hc hb

theorem gram (m : Fin 2) (ht : UnitRadius t) (hx : Good x) (hy : Outside y) :
    (⟪flow G Δ t (inside G Δ m x),externalPair G Δ m y⟫:ℂ) =
      ((t^(2*Δ):ℝ):ℂ) * Pulse.value G m 4 (Fin.append (t • x) y) := by
  rw [inside,externalPair,flow_state hc hb ht _ hx,real_inner_smul_left,
    outerState_pair hc _ (hx.shrink ht.1 ht.2) _ hy.1 hy.2,labels,
    energy_eq _ _ ht.1,Nat.cast_ofNat,Complex.ofReal_mul]
  rfl

theorem inner_germ (m i : Fin 2) (ht : UnitRadius t) (hx : Good x) (hy : Outside y) :
    (fun p => (⟪inside G Δ m (Pulse.shift x i p),flow G Δ t (externalPair G Δ m y)⟫:ℂ)) =ᶠ[𝓝 0]
      fun p => ((t^(2*Δ):ℝ):ℂ) *
        Pulse.value G m 4 (Pulse.shift (Fin.append (t • x) y) (Fin.castAdd 2 i) (t • p)) := by
  filter_upwards [(shift_near x i).eventually hx.eventually] with p hp
  rw [← flow_symm hc hb ht,gram hc hb m ht hp hy,shift_inner]

theorem outer_germ (m i : Fin 2) (ht : UnitRadius t) (hx : Good x) (hy : Outside y) :
    (fun p => (⟪externalPair G Δ m (Pulse.shift y i p),flow G Δ t (inside G Δ m x)⟫:ℂ)) =ᶠ[𝓝 0]
      fun p => ((t^(2*Δ):ℝ):ℂ) *
        Pulse.value G m 4 (Pulse.shift (Fin.append (t • x) y) (Fin.natAdd 2 i) p) := by
  filter_upwards [(shift_near y i).eventually hy.eventually] with p hp
  rw [real_inner_comm,gram hc hb m ht hx hp,shift_outer]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
