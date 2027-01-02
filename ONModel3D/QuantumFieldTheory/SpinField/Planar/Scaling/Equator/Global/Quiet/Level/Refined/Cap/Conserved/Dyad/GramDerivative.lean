module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Dual
import Mathlib.Tactic.Ring

/-! Differentiate the exact weak identity again on the exterior side. The same real response appears on both sides of its positive radial pairing. -/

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


variable (hw : Pulse.Identity G k m) (hk : Odd k) (hr : Centered G Δ)
include hc hb hw hk hr

theorem twice (ht : UnitRadius t) (hx : Good x) (hz : Good z) (b : Bool) :
    let u := total k (inside G Δ m) z
    let v := total k (dual G Δ m k b) z
    Ray.read u.1 u.2 (flow G Δ t (response G Δ m k b x)) =
      ((-(t^k):ℝ):ℂ) * Ray.read v.1 v.2 (flow G Δ t (rest (inside G Δ m x))) := by
  have hs : ContDiffAt ℝ ∞ (inside G Δ m) z := state_smooth hc _ hz
  have hd := dual_smooth hc m k b hz
  dsimp only
  rw [total_read k hs,total_read k hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := fun p => (⟪dual G Δ m k b (Pulse.shift z i p),flow G Δ t (rest (inside G Δ m x))⟫:ℂ)
  have hf : ContDiffAt ℝ ∞ f 0 := by
    apply Ray.smooth_inner
    exact (show ContDiffAt ℝ ∞ (dual G Δ m k b) (Pulse.shift z i 0)
      by rwa [Pulse.shift_zero]).comp 0 (shift_smooth z i).contDiffAt
  rw [← Ray.constant_mul _ _ _ _ hf]
  refine (Ray.congr_jet _ _ _ ?_).eq_of_nhds
  filter_upwards [(shift_near z i).eventually hz.eventually] with p hp
  rw [weak hc hb hw hk hr ht hx hp b,Complex.ofReal_mul]

theorem positive (ht : UnitRadius t) (hx : Good x) (b : Bool) :
    ⟪response G Δ m k b x,flow G Δ t (response G Δ m k b x)⟫ =
      -(t^k) * ⟪select b (total k (dual G Δ m k b) x),flow G Δ t (rest (inside G Δ m x))⟫ := by
  have he := congrArg (component b) (twice hc hb hw hk hr ht hx hx b)
  rw [component_read,component_mul,component_read] at he
  exact he

theorem estimate (hx : Good x) (b : Bool) :
    ∃ C : ℝ, ∀ t, UnitRadius t →
      |⟪response G Δ m k b x,flow G Δ t (response G Δ m k b x)⟫| ≤ t^((k:ℝ)+2*Δ) * C := by
  let u := select b (total k (dual G Δ m k b) x)
  let v := rest (inside G Δ m x)
  refine ⟨‖u‖ * ‖v‖,fun t ht => ?_⟩
  rw [positive hc hb hw hk hr ht hx b,abs_mul,abs_neg,abs_of_pos (pow_pos ht.1 k),
    Real.rpow_add ht.1,Real.rpow_natCast]
  have hh := (abs_real_inner_le_norm u (flow G Δ t v)).trans
    (mul_le_mul_of_nonneg_left (hr.2 m x hx t ht) (norm_nonneg u))
  exact (mul_le_mul_of_nonneg_left hh (pow_pos ht.1 k).le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
