module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Definition

/-! At the first occupied centered level the heat norm upper
estimate and the backward-band lower estimate coincide. This also
identifies the eigenvalue at a putative zero threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d e t : ℝ} {x y : Magnetic K Δ}

variable (h : Bottom K Δ d) (p : Profile K Δ)
include h p

theorem Bottom.orthogonal {b : ℝ} (hb : 0 ≤ b) (hd : b < d) (hx : x ∈ centered K Δ) :
    x ∈ (Band (magneticExtension K) Δ b)ᗮ := by
  have hz := centered_cut p b hx
  rw [h.below b hb hd,Submodule.mem_bot] at hz
  simpa only [hz,sub_zero] using Energy.cut_perp p.geometry.conformal p.geometry.bounded b x

theorem Bottom.decay (ht : UnitRadius t) (hx : x ∈ centered K Δ) :
    ‖flow (magneticExtension K) Δ t x‖ ≤ t^d * ‖x‖ := by
  rcases h.nonneg.eq_or_lt with hd | hd
  · rw [← hd,Real.rpow_zero,one_mul]
    exact flow_contract p.geometry.conformal p.geometry.bounded ht x
  have hl : Tendsto (fun b : ℝ => t^b * ‖x‖) (𝓝[<] d) (𝓝 (t^d * ‖x‖)) :=
    (((Real.continuous_const_rpow ht.1.ne').tendsto d).mul_const _).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with b hb
  exact Stress.Multiple.Expansion.orthogonal_decay p.geometry.conformal p.geometry.bounded
    hb.1.le ht (h.orthogonal p hb.1.le hb.2 hx)

theorem Bottom.eigen (hx : x ∈ front K Δ d) :
    Eigen (magneticExtension K) Δ d x := by
  intro t ht
  have hu := pow_le_pow_left₀ (norm_nonneg _) (h.decay p ht hx.1) 2
  have hl := Energy.form_lower p.geometry.conformal p.geometry.bounded ht hx.2
  have hp := Real.rpow_nonneg ht.1.le d
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,norm_smul_of_nonneg hp]
  linarith only [hu,mul_le_mul_of_nonneg_left hl hp]

theorem Bottom.turn (i : Fin 3) (hx : x ∈ front K Δ d) :
    Thermal.Dose.Leg.flip K Δ i x ∈ front K Δ d :=
  ⟨centered_flip p i hx.1,(flip_eigen p.geometry i (h.eigen p hx)).band⟩

theorem Bottom.limit (hx : x ∈ centered K Δ) :
    Tendsto (fun s : ℝ => (s^d)⁻¹ • flow (magneticExtension K) Δ s x)
      (𝓝[>] 0) (𝓝 (Energy.cut p.geometry.conformal p.geometry.bounded d x)) := by
  let y := Energy.cut p.geometry.conformal p.geometry.bounded d x
  have hy := h.eigen p (centered_cut p d hx)
  have ht := Threshold.vanish p.geometry.conformal p.geometry.bounded h.nonneg
    (Energy.cut_perp p.geometry.conformal p.geometry.bounded d x)
  have hl := ht.add_const y
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [Stress.Fusion.Odd.Layer.eventually_unit] with s hs
  rw [map_sub,smul_sub,hy _ hs,inv_smul_smul₀ (Real.rpow_pos_of_pos hs.1 _).ne',sub_add_cancel]

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
