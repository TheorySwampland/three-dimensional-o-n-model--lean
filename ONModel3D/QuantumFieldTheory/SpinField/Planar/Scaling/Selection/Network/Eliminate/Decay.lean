module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Series.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Ring InnerProductSpace

variable {Q : FieldLaw 2} {Δ δ p t : ℝ}

abbrev low (Q : FieldLaw 2) (Δ p : ℝ) :=
  Band (magneticExtension (normalizedKernel Q)) Δ p

abbrev step (Q : FieldLaw 2) (Δ t : ℝ) :=
  flow (magneticExtension (normalizedKernel Q)) Δ t

theorem step_bound (s : Letter.Packet.Field.Radial.System Q Δ) (ht : UnitRadius t) :
    ‖step Q Δ t‖ ≤ 1 :=
  (step Q Δ t).opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact flow_contract s.geometry.conformal s.geometry.bounded ht x

variable [FiniteDimensional ℝ (low Q Δ p)]
    {g : space Q Δ →L[ℝ] low Q Δ p} {f : low Q Δ p →L[ℝ] space Q Δ}

/-- An exterior row annihilating the input after elimination bounds its
low component. Only the orthogonal complement pays the spectral power. -/
theorem decay (s : Letter.Packet.Field.Radial.System Q Δ) (hp : 0 ≤ p)
    (ht : UnitRadius t) (h : ‖g - (low Q Δ p).orthogonalProjectionOnto‖ ≤ δ)
    {y : space Q Δ} (hy : g y = 0) :
    ‖step Q Δ t y‖ ≤ (δ + t^p) * ‖y‖ := by
  let W := low Q Δ p
  let A := step Q Δ t
  have h₀ : ‖W.starProjection y‖ ≤ δ * ‖y‖ := by
    have h₁ := (g - W.orthogonalProjectionOnto).le_of_opNorm_le h y
    rw [sub_apply,hy,zero_sub,norm_neg] at h₁
    exact h₁
  have h₁ : ‖A (W.starProjection y)‖ ≤ δ * ‖y‖ :=
    (flow_contract s.geometry.conformal s.geometry.bounded ht _).trans h₀
  have h₂ : ‖A (Wᗮ.starProjection y)‖ ≤ t^p * ‖y‖ :=
    (Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded hp ht
      (Wᗮ.starProjection_apply_mem y)).trans
      (mul_le_mul_of_nonneg_left (Wᗮ.norm_starProjection_apply_le y) (Real.rpow_nonneg ht.1.le p))
  have ha := (norm_add_le (A (W.starProjection y)) (A (Wᗮ.starProjection y))).trans
    (add_le_add h₁ h₂)
  rw [← map_add,W.starProjection_add_starProjection_orthogonal,← add_mul] at ha
  exact ha

omit [FiniteDimensional ℝ (low Q Δ p)] in
/-- The algebraic remainder takes values in the exact kernel, without
requiring the inner and outer rows to be adjoints. -/
theorem kernel (hu : IsUnit (g.comp f)) (x : space Q Δ) :
    g (Renew.remainder f g (g.comp f)⁻¹ʳ x) = 0 := by
  have h : g (f ((g.comp f)⁻¹ʳ (g x))) = g x :=
    congrArg (fun d : low Q Δ p →L[ℝ] low Q Δ p => d (g x)) (Ring.mul_inverse_cancel _ hu)
  change g (x - f ((g.comp f)⁻¹ʳ (g x))) = 0
  rw [map_sub,h,sub_self]

omit [FiniteDimensional ℝ (low Q Δ p)] in
theorem size (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2) (hd : ‖(g.comp f)⁻¹ʳ‖ ≤ 2) :
    ‖Renew.remainder f g (g.comp f)⁻¹ʳ‖ ≤ 9 := by
  let D := (g.comp f)⁻¹ʳ
  have h₁ : ‖(1 : space Q Δ →L[ℝ] space Q Δ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h₂ : ‖D.comp g‖ ≤ 2 * 2 :=
    (D.opNorm_comp_le g).trans (mul_le_mul hd hg (norm_nonneg g) (by norm_num))
  have h₃ := (f.opNorm_comp_le (D.comp g)).trans
    (mul_le_mul hf h₂ (norm_nonneg (D.comp g)) (by norm_num))
  exact (norm_sub_le (1 : space Q Δ →L[ℝ] space Q Δ) (f.comp (D.comp g))).trans
    ((add_le_add h₁ h₃).trans_eq (by norm_num))

theorem one_step (s : Letter.Packet.Field.Radial.System Q Δ) (hp : 0 ≤ p)
    (ht : UnitRadius t) (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2)
    (h : ‖g - (low Q Δ p).orthogonalProjectionOnto‖ ≤ δ)
    (hc : ‖g.comp f - 1‖ ≤ 1/2) :
    ‖step Q Δ t * Renew.remainder f g (g.comp f)⁻¹ʳ‖ ≤ (δ + t^p)*9 := by
  obtain ⟨hu,hd⟩ := invert hc
  have hx := add_nonneg ((norm_nonneg (g - (low Q Δ p).orthogonalProjectionOnto)).trans h)
    (Real.rpow_nonneg ht.1.le p)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hx (by norm_num)) fun x => ?_
  rw [mul_assoc]
  exact (decay s hp ht h (kernel hu x)).trans (mul_le_mul_of_nonneg_left
    ((Renew.remainder f g (g.comp f)⁻¹ʳ).le_of_opNorm_le (size hf hg hd) x) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
