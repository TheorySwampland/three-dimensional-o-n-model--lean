module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Centered
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Second

/-! Subtract the zero-leg projection before applying the radial
band estimate. The quadratic form of the centered state has
exactly the disconnected term removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open Stress.Shear (emptyWord pairing_empty)
open Stress.Shear.Positive (vacuum)
open Stress.Fusion.Odd.Layer (eventually_unit)
open Stress.Fusion.Odd.Vacuum (moment)
open Stress.Shear.Net.Window (empty empty_radial empty_raw empty_valid interior_of_valid)
variable (s : Field.Radial.System Q Δ)

def remainder (Q : FieldLaw 2) (Δ : ℝ) (w : Word) : space Q Δ :=
  vector (magneticExtension (normalizedKernel Q)) Δ w -
    moment (normalizedKernel Q) w • vacuum (normalizedKernel Q) Δ

include s in
theorem remainder_pair (w : Word) (ht : UnitRadius t) :
    ⟪remainder Q Δ w, flow (magneticExtension (normalizedKernel Q)) Δ t (remainder Q Δ w)⟫ =
    ⟪vector (magneticExtension (normalizedKernel Q)) Δ w,
      flow (magneticExtension (normalizedKernel Q)) Δ t
        (vector (magneticExtension (normalizedKernel Q)) Δ w)⟫ -
      moment (normalizedKernel Q) w ^ 2 := by
  have hv := empty_fixed s _ ht
  rw [Real.rpow_zero,one_smul] at hv
  have hw := (real_inner_comm (vacuum (normalizedKernel Q) Δ)
    (vector (magneticExtension (normalizedKernel Q)) Δ w)).trans (left s w)
  rw [remainder,map_sub,map_smul,hv,inner_sub_left,real_inner_smul_left,inner_sub_right,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,norm_one s,
    ← flow_symm s.geometry.conformal s.geometry.bounded ht (vacuum (normalizedKernel Q) Δ),
    hv,left s,hw]
  ring

variable {ν : Collision.State} (h : Sample ν (normalizedKernel Q))
include h s

theorem remainder_limit (hΔ : 0 < Δ) (hp : p < 2*Δ) (w : Word) (he : Even w.length) :
    Tendsto (fun t : ℝ => t^(-p) * ⟪remainder Q Δ w,
      flow (magneticExtension (normalizedKernel Q)) Δ t (remainder Q Δ w)⟫)
      (𝓝[>] 0) (𝓝 0) := by
  have hl := (centered h s.geometry hΔ hp w.label w.label he w.distinct
    (Fusion.Odd.Layer.centered_outer w)).const_mul (w.scale Δ)⁻¹
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_unit] with t ht
  have hi := Fusion.Odd.Layer.normalized_read s.geometry.conformal s.geometry.bounded w w ht
  rw [Fusion.Odd.Layer.normalized,smul_apply,real_inner_smul_right,sub_mul,one_mul,
    Real.rpow_sub ht.1,div_eq_mul_inv] at hi
  have hw := right s w
  rw [real_inner_comm,left s w] at hw
  have hu : ⟪vector (magneticExtension (normalizedKernel Q)) Δ w,
      flow (magneticExtension (normalizedKernel Q)) Δ t
        (vector (magneticExtension (normalizedKernel Q)) Δ w)⟫ =
      (w.scale Δ)⁻¹ * (t ^ ((w.length:ℝ)*Δ) * normalizedKernel Q (w.length+w.length)
        (Fin.append w.label w.label) (Fin.append w.outer ((t • ·) ∘ w.point))) := by
    apply mul_left_cancel₀ (inv_ne_zero (Real.rpow_pos_of_pos ht.1 Δ).ne')
    rw [hi]
    ring
  have hw' := congrArg (moment (normalizedKernel Q) w * ·) hw
  rw [remainder_pair s w ht,hu,sq,hw']
  unfold moment
  ring

theorem orthogonal (hΔ : 0 < Δ) (hp : p < 2*Δ) (w : Word) (he : Even w.length) :
    remainder Q Δ w ∈ (Band (magneticExtension (normalizedKernel Q)) Δ p)ᗮ :=
  fun _ hx => Fusion.Odd.Second.band_zero s.geometry.conformal s.geometry.bounded hx
    (remainder_limit s h hΔ hp w he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum
end
