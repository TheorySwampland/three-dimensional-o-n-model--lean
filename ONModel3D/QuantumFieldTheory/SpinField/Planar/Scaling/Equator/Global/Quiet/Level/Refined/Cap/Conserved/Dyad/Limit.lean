module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.GramDerivative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Second
import Mathlib.Tactic.Linarith

/-! The strict inequality k + 2Δ > 4 places each real differentiated-pair response above the full energy-four band. -/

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


open Stress.Fusion.Odd.Layer (eventually_unit)

variable (hw : Pulse.Identity G k m) (hk : Odd k) (hr : Centered G Δ)
    (hΔ : 4 < (k:ℝ)+2*Δ)
include hc hb hw hk hr hΔ

theorem limit (hx : Good x) (b : Bool) :
    Tendsto (fun t => t^(-(4:ℝ)) *
      ⟪response G Δ m k b x,flow G Δ t (response G Δ m k b x)⟫)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := estimate hc hb hw hk hr hx b
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : 0 < -(4:ℝ)+((k:ℝ)+2*Δ) := by linarith only [hΔ]
  have hl := (ht.rpow_const (Or.inr hp.le)).mul_const C
  rw [Real.zero_rpow hp.ne',zero_mul] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_unit] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
    Real.rpow_add ht.1,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t ht) (Real.rpow_nonneg ht.1.le _)

theorem orthogonal (hx : Good x) (b : Bool) {u : Space G Δ} (hu : u ∈ Band G Δ 4) :
    ⟪u,response G Δ m k b x⟫ = 0 :=
  Stress.Fusion.Odd.Second.band_zero hc hb hu (limit hc hb hw hk hr hΔ hx b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
