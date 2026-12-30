module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Mirror
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A tensor with rotation invariant pairings. The divergence contracted with
the separation has pairings which depend on the length of the separation
only. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Filter QFTInfra.Foundation
open Stress (Tensor)
open scoped Topology Matrix InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The pairings are invariant when the separation of the second point from
the reflected first point is turned. -/
@[expose] def Isotropic (T : Point 2 → Fin 3 → Fin 3 → E) : Prop :=
  ∀ (O : Tensor), Oᵀ * O = 1 → ∀ x y x' y' : Point 2, 0 < x 0 → 0 < y 0 → 0 < x' 0 → 0 < y' 0 →
    y' - timeFlip *ᵥ x' = O *ᵥ (y - timeFlip *ᵥ x) → ∀ u v u' v' w q : Point 2,
    timeFlip *ᵥ u' = O *ᵥ (timeFlip *ᵥ u) → timeFlip *ᵥ v' = O *ᵥ (timeFlip *ᵥ v) →
    ⟪paired T x' u' v',paired T y' (O *ᵥ w) (O *ᵥ q)⟫_ℂ = ⟪paired T x u v,paired T y w q⟫_ℂ

/-- The reflection which exchanges two vectors of equal length. -/
theorem exists_turn {ξ ξ' : Point 2} (h : ∑ i, ξ i^2 = ∑ i, ξ' i^2) :
    ∃ O : Tensor, Oᵀ * O = 1 ∧ O *ᵥ ξ = ξ' := by
  by_cases he : ξ = ξ'
  · exact ⟨1,by simp,by rw [he,Matrix.one_mulVec]⟩
  let n := ξ - ξ'
  let s := ∑ i, n i^2
  have hs : 0 < s := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr he)
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ i,by
      have : n i ≠ 0 := hi
      positivity⟩
  have hs' : s ≠ 0 := hs.ne'
  let O : Tensor := Matrix.of fun i j => (if i = j then 1 else 0) - 2 * n i * n j / s
  have hsum : s = n 0^2 + n 1^2 + n 2^2 := Fin.sum_univ_three _
  refine ⟨O,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have h₁ : ∑ k, Oᵀ i k * O k j = (if i = j then 1 else 0) - 4 * n i * n j / s + 4 * n i * n j * s / s^2 := by
      simp only [O,Matrix.transpose_apply,Matrix.of_apply,Fin.sum_univ_three]
      rw [hsum] at hs' ⊢
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    rw [h₁]
    field_simp
    ring
  · have hd : n 0 * ξ 0 + n 1 * ξ 1 + n 2 * ξ 2 = s/2 := by
      have h₁ : ξ 0^2 + ξ 1^2 + ξ 2^2 = ξ' 0^2 + ξ' 1^2 + ξ' 2^2 :=
        (Fin.sum_univ_three _).symm.trans (h.trans (Fin.sum_univ_three _))
      rw [hsum]
      simp only [n,Pi.sub_apply]
      linear_combination (1/2) * h₁
    funext i
    have h₁ : (O *ᵥ ξ) i = ξ i - 2 * n i / s * (n 0 * ξ 0 + n 1 * ξ 1 + n 2 * ξ 2) := by
      refine (Fin.sum_univ_three fun j => O i j * ξ j).trans ?_
      simp only [O,Matrix.of_apply]
      fin_cases i <;> simp <;> ring
    rw [h₁,hd]
    have h₃ : 2 * n i / s * (s/2) = n i := by field_simp
    rw [h₃]
    simp [n]

/-- Difference quotients in the frame of an orthogonal matrix. -/
@[expose] def quotient (T : Point 2 → Fin 3 → Fin 3 → E) (O : Tensor) (x v : Point 2) (h : ℝ) : E :=
  ∑ a, (paired T (x + h • (O *ᵥ Pi.single a 1)) (O *ᵥ Pi.single a 1) v - paired T x (O *ᵥ Pi.single a 1) v)

theorem quotient_limit {T : Point 2 → Fin 3 → Fin 3 → E} {x : Point 2}
    (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x) (O : Tensor) (hO : O * Oᵀ = 1) (v : Point 2) :
    Tendsto (fun h : ℝ => (h:ℂ)⁻¹ • quotient T O x v h) (𝓝[≠] 0) (𝓝 (divergence T x v)) := by
  rw [← divergence_frame hT v O hO]
  simp only [quotient,Finset.smul_sum]
  refine tendsto_finsetSum _ fun a _ => ?_
  have h₁ := (paired_differentiable hT (O *ᵥ Pi.single a 1) v).hasFDerivAt.hasLineDerivAt (O *ᵥ Pi.single a 1)
  have h₂ := h₁.tendsto_slope_zero
  refine h₂.congr fun h => ?_
  rw [← Complex.ofReal_inv,Complex.coe_smul]

private theorem quotient_pair {T : Point 2 → Fin 3 → Fin 3 → E} (hT : Isotropic T) {O : Tensor}
    (hO : Oᵀ * O = 1) {x y x' y' v w v' : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) (hx' : 0 < x' 0)
    (hy' : 0 < y' 0) (hs : y' - timeFlip *ᵥ x' = O *ᵥ (y - timeFlip *ᵥ x))
    (hv : timeFlip *ᵥ v' = O *ᵥ (timeFlip *ᵥ v)) :
    ∀ᶠ h : ℝ in 𝓝 0, ⟪quotient T (timeFlip * O) x' v' h,quotient T O y' (O *ᵥ w) h⟫_ℂ =
      ⟪quotient T timeFlip x v h,quotient T 1 y w h⟫_ℂ := by
  have hθ : timeFlip * timeFlip = 1 := by
    have h := timeFlip_orthogonal
    rwa [show timeFlipᵀ = timeFlip by rw [timeFlip,Matrix.diagonal_transpose]] at h
  have hpos (x q : Point 2) (hx : 0 < x 0) : ∀ᶠ h : ℝ in 𝓝 0, 0 < (x + h • q) 0 := by
    have hc : Continuous fun h : ℝ => (x + h • q) 0 := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    have h₀ : (x + (0:ℝ) • q) 0 = x 0 := by simp
    exact hc.continuousAt.tendsto.eventually_const_lt (by rwa [h₀])
  have hall (x : Point 2) (A : Tensor) (hx : 0 < x 0) :
      ∀ᶠ h : ℝ in 𝓝 0, ∀ a, 0 < (x + h • (A *ᵥ Pi.single a 1)) 0 := eventually_all.mpr fun a => hpos x _ hx
  filter_upwards [hall x timeFlip hx,hall y 1 hy,hall x' (timeFlip * O) hx',hall y' O hy'] with h h₁ h₂ h₃ h₄
  have hsep (a b : Fin 3) (α β : ℝ) : (y' + β • (O *ᵥ Pi.single b 1)) -
      timeFlip *ᵥ (x' + α • ((timeFlip * O) *ᵥ Pi.single a 1)) =
      O *ᵥ ((y + β • ((1 : Tensor) *ᵥ Pi.single b 1)) - timeFlip *ᵥ (x + α • (timeFlip *ᵥ Pi.single a 1))) := by
    have e₁ : timeFlip *ᵥ (x' + α • ((timeFlip * O) *ᵥ Pi.single a 1)) =
        timeFlip *ᵥ x' + α • (O *ᵥ Pi.single a 1) := by
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,← mul_assoc,hθ,one_mul]
    have e₂ : timeFlip *ᵥ (x + α • (timeFlip *ᵥ Pi.single a 1)) = timeFlip *ᵥ x + α • Pi.single a 1 := by
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hθ,Matrix.one_mulVec]
    have e₃ : (y + β • ((1 : Tensor) *ᵥ Pi.single b 1)) - (timeFlip *ᵥ x + α • Pi.single a 1) =
        (y - timeFlip *ᵥ x) + (β • Pi.single b 1 - α • Pi.single a 1) := by rw [Matrix.one_mulVec]; abel
    rw [e₁,e₂,e₃,Matrix.mulVec_add,← hs,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul]
    abel
  have hu (a : Fin 3) : timeFlip *ᵥ ((timeFlip * O) *ᵥ Pi.single a 1) =
      O *ᵥ (timeFlip *ᵥ (timeFlip *ᵥ Pi.single a 1)) := by
    rw [Matrix.mulVec_mulVec,← mul_assoc,hθ,one_mul,Matrix.mulVec_mulVec (Pi.single a 1),hθ,Matrix.one_mulVec]
  have hw (b : Fin 3) : O *ᵥ Pi.single b 1 = O *ᵥ ((1 : Tensor) *ᵥ Pi.single b 1) := by rw [Matrix.one_mulVec]
  have key (a b : Fin 3) (α β : ℝ) (k₁ : 0 < (x + α • (timeFlip *ᵥ Pi.single a 1)) 0)
      (k₂ : 0 < (y + β • ((1 : Tensor) *ᵥ Pi.single b 1)) 0)
      (k₃ : 0 < (x' + α • ((timeFlip * O) *ᵥ Pi.single a 1)) 0)
      (k₄ : 0 < (y' + β • (O *ᵥ Pi.single b 1)) 0) :=
    hT O hO _ _ _ _ k₁ k₂ k₃ k₄ (hsep a b α β) (timeFlip *ᵥ Pi.single a 1) v
      ((timeFlip * O) *ᵥ Pi.single a 1) v' ((1 : Tensor) *ᵥ Pi.single b 1) w (hu a) hv
  have z₀ (x q : Point 2) : x + (0:ℝ) • q = x := by rw [zero_smul,add_zero]
  simp only [quotient,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [inner_sub_left,inner_sub_right]
  have c₁ := key b a h h (h₁ b) (h₂ a) (h₃ b) (h₄ a)
  have c₂ := key b a h 0 (h₁ b) (by rwa [z₀]) (h₃ b) (by rwa [z₀])
  have c₃ := key b a 0 h (by rwa [z₀]) (h₂ a) (by rwa [z₀]) (h₄ a)
  have c₄ := key b a 0 0 (by rwa [z₀]) (by rwa [z₀]) (by rwa [z₀]) (by rwa [z₀])
  simp only [z₀,← hw] at c₁ c₂ c₃ c₄
  rw [c₁,c₂,c₃,c₄]

/-- The pairing of two divergences is invariant. -/
theorem divergence_pair {T : Point 2 → Fin 3 → Fin 3 → E} (hT : Isotropic T)
    (hd : ∀ x : Point 2, 0 < x 0 → ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x) {O : Tensor}
    (hO : Oᵀ * O = 1) {x y x' y' v w v' : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) (hx' : 0 < x' 0)
    (hy' : 0 < y' 0) (hs : y' - timeFlip *ᵥ x' = O *ᵥ (y - timeFlip *ᵥ x))
    (hv : timeFlip *ᵥ v' = O *ᵥ (timeFlip *ᵥ v)) :
    ⟪divergence T x' v',divergence T y' (O *ᵥ w)⟫_ℂ = ⟪divergence T x v,divergence T y w⟫_ℂ := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hθ' : timeFlip * timeFlipᵀ = 1 := mul_eq_one_comm.mp timeFlip_orthogonal
  have hp : (timeFlip * O) * (timeFlip * O)ᵀ = 1 := by
    rw [Matrix.transpose_mul,mul_assoc,← mul_assoc O,hO',one_mul,hθ']
  have h₁ := (quotient_limit (hd x' hx') (timeFlip * O) hp v').inner (𝕜 := ℂ)
    (quotient_limit (hd y' hy') O hO' (O *ᵥ w))
  have h₂ := (quotient_limit (hd x hx) timeFlip hθ' v).inner (𝕜 := ℂ)
    (quotient_limit (hd y hy) 1 (by simp) w)
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [(quotient_pair hT hO (w := w) hx hy hx' hy' hs hv).filter_mono nhdsWithin_le_nhds] with h hh
  rw [inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
