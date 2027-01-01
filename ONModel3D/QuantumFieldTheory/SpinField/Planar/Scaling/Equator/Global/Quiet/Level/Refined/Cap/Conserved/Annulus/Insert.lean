module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Annulus.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two radial contractions transfer the half-radius estimate to the entire insertion annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus

open Critical QFTInfra.Foundation Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress (magneticExtension)
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {z : Point 2}
local notation "K₀" => normalizedKernel Q
local notation "G₀" => magneticExtension (normalizedKernel Q)
variable (s : System Q Δ)


variable {ι : Type} [Fintype ι] {t u : ℝ} (hw : WickLaw Q Δ)
include s hw

theorem sandwich (hz : radius z = 1/2) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 < u) (hu' : u ≤ 1) (hs : t * Buffer.shrink * u = 1/16)
    (i : Fin 2) (w : ι → Word) (c : ι → ℝ) :
    mass Δ (t • z) * ‖combine w c (inserted G₀ Δ (t • z) i)‖ ≤
      price Δ * ‖combine w c (vector G₀ Δ)‖ := by
  let c' := fun j => c j / Buffer.weight Δ (w j)
  let x := reduce hu hu' ∘ w
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hm := symmetric_bound (price_pos Δ) (step hz i) (basis G₀ Δ)
    (orbit s hw hz i) (Buffer.symmetric hc hz i) x c'
  have hl := (scale_bound hc hb ht ht' (step hz i ∘ x) c').trans
    (hm.trans (mul_le_mul_of_nonneg_left (scale_bound hc hb hu hu' w c') (price_pos Δ).le))
  have he : combine w c' (basis G₀ Δ) = combine w c (vector G₀ Δ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [basis,← mul_smul,show c' j * Buffer.weight Δ (w j) = c j from
      div_mul_cancel₀ _ (Buffer.weight_pos _ _).ne']
  have hf : combine (reduce ht ht' ∘ step hz i ∘ x) c' (basis G₀ Δ) =
      mass Δ (t • z) • combine w c (inserted G₀ Δ (t • z) i) := by
    rw [combine,combine,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x,Function.comp_apply,basis_insert G₀ Δ hz i _ ht ht' hu hu' hs,
      inserted,← mul_smul]
    have hp := (Buffer.weight_pos Δ (w j)).ne'
    unfold c'
    congr 1
    field_simp
  rw [he,hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _)] at hl
  exact hl

theorem insert (h₁ : 1/8 ≤ radius z) (h₂ : radius z ≤ 1/2)
    (i : Fin 2) (w : ι → Word) (c : ι → ℝ) :
    ‖combine w c (inserted G₀ Δ z i)‖ ≤
      (price Δ / (1/8:ℝ)^Δ) * ‖combine w c (vector G₀ Δ)‖ := by
  let t := 2 * radius z
  have ht : 0 < t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith
  have hu' : Buffer.shrink / t ≤ 1 := by
    rw [div_le_iff₀ ht]
    unfold t Buffer.shrink
    linarith
  have hz : radius (t⁻¹ • z) = 1/2 := by
    rw [radius_smul (inv_nonneg.mpr ht.le),inv_mul_eq_div,div_eq_iff ht.ne']
    unfold t
    ring
  have hs : t * Buffer.shrink * (Buffer.shrink / t) = 1/16 := by
    unfold Buffer.shrink
    field_simp
    norm_num
  have hl := sandwich s hw hz ht ht' (div_pos Buffer.shrink_pos ht) hu' hs i w c
  rw [smul_inv_smul₀ ht.ne'] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/8) Δ),
    mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by norm_num) h₁ (by linarith only [hw.lower] : 0 ≤ Δ))
    (norm_nonneg _)).trans hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus
end
