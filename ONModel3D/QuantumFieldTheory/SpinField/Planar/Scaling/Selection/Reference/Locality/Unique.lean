module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Characterization
import Mathlib.Tactic.Linarith

/-! Uniqueness of the perturbed two-ended solution. The same estimate
now controls any transported response, even if it was constructed using
a different norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Boundary Response

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {C δ : ℝ} (h : Stable D ρ C)

include h

theorem compare {a a' : ∀ i, V i} {x x' : E 0 × (∀ i, V i)}
    (hm : budget C * δ ≤ 1/2) (hx : h.output a = x) (hx' : h.output a' = x')
    (hd : ‖a - a'‖ ≤ δ * ‖x - x'‖) : x = x' := by
  have he := (h.output_bound (a - a')).trans (mul_le_mul_of_nonneg_left hd h.budget_nonneg)
  rw [map_sub, hx, hx', ← mul_assoc] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
    linarith only [he, mul_le_mul_of_nonneg_right hm (norm_nonneg (x-x'))]))

variable {J : E 0 →L[𝕜] V 0} {L : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}
    {y w w' : ∀ i, V i} {b b' : E 0} (hd : 0 ≤ δ) (hm : budget C * δ ≤ 1/2)
    (hj : ‖J - D.B 0‖ ≤ δ) (hl : ∀ j, ‖L j - D.A j‖ ≤ ‖ρ‖ ^ j.succ.val * δ)
    (hy : ∀ j : Fin m, y j.succ = D.A j (y j.castSucc))
include hd hm hj hl hy

theorem unique (hs : Normalized D J L y b w) (hs' : Normalized D J L y b' w') :
    b = b' ∧ w = w' := by
  let x := (b, scale ρ⁻¹ w)
  let x' := (b', scale ρ⁻¹ w')
  have h1 : scale ρ x.2 = w := scale_inv h.unit _
  have h2 : scale ρ x'.2 = w' := scale_inv h.unit _
  have hf := fixed h hy x (J := J) (L := L) (by rwa [h1])
  have hf' := fixed h hy x' (J := J) (L := L) (by rwa [h2])
  have he : x = x' := by
    apply compare h hm hf hf'
    rw [add_sub_add_left_eq_sub, ← map_sub]
    refine change_bound h.unit h.small hd hj ?_ _
    intro j
    refine (hl j).trans (mul_le_mul_of_nonneg_right ?_ hd)
    rw [Fin.val_succ, pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.small)
  exact ⟨congrArg Prod.fst he, h1.symm.trans ((congrArg (fun z => scale ρ z.2) he).trans h2)⟩

/-- An estimate for the given solution, without a new choice of the
input coefficients. -/
theorem estimate (hs : Normalized D J L y b w) :
    ‖b‖ ≤ Response.price C δ * ‖y‖ ∧
    ∀ i, ‖w i‖ ≤ ‖ρ‖ ^ i.val * (Response.price C δ * ‖y‖) := by
  obtain ⟨b₀, w₀, he⟩ := Response.linear h hd hm hj hl
  obtain ⟨hb, hw, hz⟩ := he y
  obtain ⟨rfl, rfl⟩ := unique h hd hm hj hl hy (hz hy) hs
  exact ⟨hb, hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
