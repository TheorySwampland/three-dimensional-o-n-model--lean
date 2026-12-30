module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Partition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Chain
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fading of a square controls the norm of its factor on heated vectors. A projection
that is nearly the identity on the terms of the vacuum partition thus nearly fixes the
heated unit ball after a suitable dilation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E} {M : ℝ → VonNeumannAlgebra E}
    {B : Set (E →L[ℂ] E)} {J : Conjugation E}


theorem Fading.control {A : E →L[ℂ] E} (ha : Fading Ω l p (star A * A)) (h : Heats J l p)
    {η : ℝ} (hη : 0 < η) (hn : ‖A Ω‖ ≤ η) :
    ∀ᶠ t in atTop, ∀ y, ‖y‖ ≤ 1 → ‖lowered l t A (p 1 y)‖ ≤ 2 * η := by
  have hs (X : E →L[ℂ] E) (x : E) : ‖⟪x, (star X * X) x⟫_ℂ‖ = ‖X x‖ ^ 2 := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, norm_pow]
    change ‖(‖X x‖ : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, norm_norm]
  obtain ⟨T,hT⟩ := ha (η ^ 2) (by positivity)
  filter_upwards [eventually_ge_atTop T] with t ht y hy
  let X := lowered l t A
  let z := p 1 y
  have hz : ‖z‖ ≤ 1 := (h.contract _ zero_le_one _).trans hy
  have he : lowered l t (star A * A) = star X * X := by
    unfold lowered X
    rw [map_mul, map_star]
  have h₁ := hT t ht y y
  rw [he] at h₁
  have h₂ : ‖⟪Ω, (star A * A) Ω⟫_ℂ * ⟪z, z⟫_ℂ‖ ≤ η ^ 2 := by
    rw [norm_mul, hs]
    exact (mul_le_of_le_one_right (sq_nonneg _) ((norm_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg z]))).trans (pow_le_pow_left₀ (norm_nonneg _) hn _)
  have h₃ : η ^ 2 * ‖y‖ * ‖y‖ ≤ η ^ 2 :=
    (mul_le_of_le_one_right (by positivity) hy).trans (mul_le_of_le_one_right (sq_nonneg _) hy)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  change ‖X z‖ ^ 2 ≤ _
  rw [← hs]
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add (h₁.trans h₃) h₂).trans (by nlinarith [sq_nonneg η]))

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem bound_sum {η δ : ℝ} {n : ℕ} (hd : δ = η / 4 / ((n:ℝ) + 1))
    (hδ : 0 < δ) {a : E} {b : Fin n → E}
    (ha : ‖a‖ ≤ 2 * (η / 4)) (hb : ∀ i, ‖b i‖ ≤ 2 * δ) : ‖a + ∑ i, b i‖ ≤ η := by
  have h : ((n:ℝ) + 1) * δ = η / 4 := by
    rw [hd, mul_div_cancel₀ _ (by positivity)]
  refine (norm_add_le _ _).trans ((add_le_add ha ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i _ => hb i)))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- A projection adapted to the finite family gives a single approximation for the
whole heated unit ball. -/
theorem Grain.control (G : Grain Ω l p M B) (h : Heats J l p) (hd : DenseRange (p 1))
    (hm : Monotone M) {η : ℝ} (hη : 0 < η) :
    ∃ (s : ℝ), 0 < s ∧ ∃ (n : ℕ) (ξ : Fin n → E) (δ : ℝ), 0 < δ ∧
      ∀ Q ∈ M s, IsStarProjection Q → (∀ i, ‖ξ i - Q (ξ i)‖ ≤ δ) →
        ∃ t, ∀ y, ‖y‖ ≤ 1 → ‖p 1 y - lowered l t Q (p 1 y)‖ ≤ η := by
  obtain ⟨n,s,hs,R,f,he,hn,hr,hf⟩ := G.parts hd hm (η := η / 4) (by positivity)
  let δ := η / 4 / ((n:ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨s,hs,n,fun i => f i Ω,δ,hδ,fun Q hQ hq hξ => ?_⟩
  have hc : ‖1 - Q‖ ≤ 1 := IsStarProjection.norm_le _ hq.one_sub
  have hi (i : Fin n) := (hf i (1 - Q) (sub_mem (one_mem _) hQ) hc).control h hδ (hξ i)
  obtain ⟨t,ht,ht'⟩ := ((hr.control h (η := η / 4) (by positivity) hn).and (eventually_all.mpr hi)).exists
  let u := (l (-t)).conjStarAlgEquiv
  have hw : ‖u (1 - Q)‖ ≤ 1 := (StarAlgEquiv.norm_map u (1 - Q)).trans_le hc
  refine ⟨t,fun y hy => ?_⟩
  let z := p 1 y
  have h₁ : u R z + ∑ i, u (f i) z = z := by
    have h₂ := congrArg u he
    rw [map_add,map_sum,map_one] at h₂
    simpa only [add_apply, sum_apply, one_apply_eq_self] using DFunLike.congr_fun h₂ z
  have h₃ : z - u Q z = u (1 - Q) (u R z) + ∑ i, u ((1 - Q) * f i) z := by
    simp only [map_mul, mul_apply_eq_comp, ← map_sum, ← map_add]
    rw [h₁,map_sub,map_one,sub_apply,one_apply_eq_self]
  change ‖z - u Q z‖ ≤ η
  rw [h₃]
  refine bound_sum (η := η) rfl hδ ?_ fun i => ht' i y hy
  exact ((u _).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (ht y hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
