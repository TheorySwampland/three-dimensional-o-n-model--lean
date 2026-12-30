module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Dichotomy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Laurent shift of a radial dilation is invertible through every open spectral gap. Backward orbits give the inverse bound on the low band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Critical
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow UnitRadius band_invariant band_restore)
open Stress.Multiple.Expansion (orthogonal_decay)
open Eliminate (low)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Ring InnerProductSpace

variable {Q : FieldLaw 2} {Δ p q B γ : ℝ} (s : Spectrum Q Δ)
local notation "K" => normalizedKernel Q

include s

/-- Invert at every weight strictly between the two edges of the gap. -/
theorem radial_unit (hB : 1 < B) (hq : 0 ≤ q) (he : low Q Δ q = low Q Δ p)
    (hγ : B^p < γ) (hγ' : γ < B^q) :
    IsUnit (1 - Line.move 1 (γ • radial K Δ B)) := by
  have hc := s.system.geometry.conformal
  have hb := s.system.geometry.bounded
  have hB₀ := one_pos.trans hB
  have hp := Real.rpow_pos_of_pos hB₀ p
  have hγ₀ := hp.trans hγ
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr hB₀,inv_le_one_of_one_le₀ hB.le⟩
  let W := low Q Δ p
  let _ : FiniteDimensional ℝ W := s.system.finite p
  let T := γ • radial K Δ B
  let A := (T.comp W.subtypeL).codRestrict W fun y =>
    W.smul_mem γ (band_invariant hc hb ht p _ y.property)
  have ha (x : W) : ∃ y : W, A y = x ∧ ‖y‖ ≤ (B^p/γ) * ‖x‖ := by
    obtain ⟨z,hz,hr,hz'⟩ := band_restore hc hb x.property ht
    refine ⟨γ⁻¹ • (⟨z,hz⟩ : W),Subtype.ext ?_,?_⟩
    · change γ • flow _ Δ B⁻¹ (γ⁻¹ • z) = x.val
      rw [map_smul,hr,smul_inv_smul₀ hγ₀.ne']
    · change ‖γ⁻¹ • z‖ ≤ (B^p/γ) * ‖x.val‖
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hγ₀.le)]
      rw [Real.inv_rpow hB₀.le,Real.rpow_neg hB₀.le,inv_inv] at hz'
      exact (mul_le_mul_of_nonneg_left hz' (inv_nonneg.mpr hγ₀.le)).trans_eq
        (show γ⁻¹ * (‖x‖ * B^p) = B^p / γ * ‖x‖ by ring)
  have hs : Function.Surjective A := fun x => (ha x).imp fun _ hy => hy.1
  have hi : Function.Injective A := (LinearMap.injective_iff_surjective
      (f := (A : W →ₗ[ℝ] W))).mpr hs
  have hu : IsUnit A := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,hs⟩
  have hl : ‖A⁻¹ʳ‖ ≤ B^p/γ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hp.le hγ₀.le) fun x => ?_
    obtain ⟨y,hy,hY⟩ := ha x
    have hh : A⁻¹ʳ x = y := hi ((show A (A⁻¹ʳ x) = x from
      congrArg (fun L : W →L[ℝ] W => L x) (Ring.mul_inverse_cancel _ hu)).trans hy.symm)
    rw [hh]
    exact hY
  refine shifted_unit T W.subtypeL W.orthogonalProjectionOnto A A⁻¹ʳ
    W.orthogonalProjectionOnto_mem_subspace_eq_self (fun _ => rfl) ?_
    (Ring.mul_inverse_cancel _ hu) (Ring.inverse_mul_cancel _ hu)
    (hl.trans_lt ((div_lt_one hγ₀).mpr hγ))
  have hc' : γ * (B⁻¹)^q < 1 := by
    rw [Real.inv_rpow hB₀.le,← div_eq_mul_inv]
    exact (div_lt_one (Real.rpow_pos_of_pos hB₀ q)).mpr hγ'
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_) hc'
  intro x
  change ‖γ • flow _ Δ B⁻¹ (x - W.starProjection x)‖ ≤ _
  rw [norm_smul_of_nonneg hγ₀.le,mul_assoc]
  have hx : x - W.starProjection x ∈ (low Q Δ q)ᗮ := by
    rw [he]
    exact W.sub_starProjection_mem_orthogonal x
  have hnorm : ‖x - W.starProjection x‖ ≤ ‖x‖ := by
    rw [← W.starProjection_orthogonal_val]
    exact Wᗮ.norm_orthogonalProjectionOnto_apply_le _
  exact mul_le_mul_of_nonneg_left ((orthogonal_decay hc hb hq ht hx).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg ht.1.le q))) hγ₀.le

/-- A common window just above the first magnetic energy. -/
theorem window : ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ δ →
    Δ + 4*σ < 3/2 ∧ low Q Δ (Δ+4*σ) = low Q Δ Δ ∧
    ∀ B : ℝ, 1 < B → IsUnit (1 - Line.move 1 (B^(Δ+2*σ) • radial K Δ B)) := by
  obtain ⟨δ,hδ,hg⟩ := Height.band_eq s.system Δ
  refine ⟨min δ (1/4) / 4,div_pos (lt_min hδ (by norm_num)) (by norm_num),fun σ hp hs => ?_⟩
  have h₁ : 4*σ ≤ δ := by linarith only [hs,min_le_left δ (1/4)]
  have h₂ : 4*σ ≤ 1/4 := by linarith only [hs,min_le_right δ (1/4)]
  have he := hg (Δ+4*σ) (by linarith only [hp]) (by linarith only [h₁])
  refine ⟨by linarith only [h₂,s.small],he,fun B hB => ?_⟩
  exact radial_unit s hB (show 0 ≤ Δ+4*σ by linarith only [hp,s.positive])
    he
    (Real.rpow_lt_rpow_of_exponent_lt hB (by linarith only [hp]))
    (Real.rpow_lt_rpow_of_exponent_lt hB (by linarith only [hp]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
