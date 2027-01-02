module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cancel the radial, leg and derivative scaling powers in each marked chart. The resulting matrix element is precisely the derivative at that leg of the original magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective size_frame)
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (exterior)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {n k : ℕ} {m : Fin 2} {y : Config 2 (n+1)}
    {i : Fin (n+1)} {B : Tensor} {p : Point 2}
    {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Stress.WardFlux (magneticState magneticState_inner magnet)
open Ray (jet Symbol)
variable (hc : G.IsConformal (fun _ => Δ))

include hc

theorem smooth_exposed (m : Fin 2) {z : Config 2 n} (hz : Good z) :
    ContDiffAt ℝ ∞ (exposed G m z) 0 := by
  have hs : ContDiff ℝ ∞ (fun p => (Fin.cons p (inversion ∘ z) : Config 2 (n+1))) := by
    refine contDiff_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => exact contDiff_id
    | succ i => exact contDiff_const
  exact (value_smooth hc m (Flux.exterior_inj hz)).comp 0 hs.contDiffAt

theorem symbol_test {u v : Space G Δ} (h : Symbol hc m k u v)
    {z : Config 2 n} (hz : Good z) :
    (Stress.Insertion.Radial.size Δ z:ℂ) * Ray.read u v (state G Δ (label m n) z) =
      jet (axis 0) (axis 1) k (exposed G m z) 0 := by
  have he : (fun p => (⟪magneticState hc m p,state G Δ (label m n) z⟫:ℂ)) =ᶠ[𝓝 0]
      fun p => (Stress.Insertion.Radial.size Δ z:ℂ)⁻¹ * exposed G m z p := by
    filter_upwards [continuous_radius.continuousAt.eventually_lt_const
      (by simp [radius] : radius (0:Point 2) < 1)] with p hp
    rw [magneticState_inner hc m _ hp hz,magnet,exposed,value,spin,← label_cons,
      Fin.comp_cons,Complex.ofReal_mul,← Complex.ofReal_inv]
    rfl
  rw [h,(Ray.congr_jet _ _ _ he).eq_of_nhds,
    Ray.constant_mul _ _ _ _ (smooth_exposed hc m hz),
    mul_inv_cancel_left₀ (by exact_mod_cast (size_pos Δ hz).ne')]

def derivative (G : ScalarStressKernel 2 (Fin 2)) (k : ℕ) (m : Fin 2)
    {n : ℕ} (y : Config 2 n) (i : Fin n) : ℂ :=
  jet (axis 0) (axis 1) k (fun p => value G m n (shift y i p)) 0

theorem scale_jet (hy : Function.Injective y) (a : Place y i) (m : Fin 2) (k : ℕ) :
    derivative G k m y i =
    ((a.scale^(((n+1:ℕ):ℝ)*Δ):ℝ):ℂ) * ((a.scale:ℂ)^k *
      jet (axis 0) (axis 1) k (exposed G m a.point) 0) := by
  let L := a.scale • ContinuousLinearMap.id ℝ (Point 2)
  have hs : ContDiffAt ℝ ∞ (fun p => value G m (n+1) (shift y i p)) 0 :=
    (value_smooth hc m (show Function.Injective (shift y i 0) by rwa [shift_zero])).comp
      0 (shift_smooth y i).contDiffAt
  have hl : ContDiffAt ℝ ∞ (exposed G m a.point) (L 0) := by
    rw [map_zero]
    exact smooth_exposed hc m a.good
  have ht := (Ray.scale_change (axis (d:=2) 0) (axis 1) a.scale).linear k (x := 0) hl
  rw [map_zero] at ht
  have he := (Ray.congr_jet (axis 0) (axis 1) k (a.germ hc m hy)).eq_of_nhds
  have hn := (Real.rpow_pos_of_pos a.pos (((n+1:ℕ):ℝ)*Δ)).ne'
  rw [← ht]
  change _ = _ * jet _ _ _ (fun p => exposed G m a.point (a.scale • p)) 0
  rw [he,Ray.constant_mul _ _ _ _ hs,Real.rpow_neg a.pos.le,Complex.ofReal_inv,
    mul_inv_cancel_left₀ (by exact_mod_cast hn)]
  rfl

theorem term_eq {u v : Space G Δ} (h : Symbol hc m k u v)
    (hy : Function.Injective y) (a : Place y i) :
    derivative G k m y i =
      (term G Δ k m a u:ℂ) + Complex.I * term G Δ k m a v := by
  rw [scale_jet hc hy a,← symbol_test hc h a.good,Ray.read,term,term]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse
end
