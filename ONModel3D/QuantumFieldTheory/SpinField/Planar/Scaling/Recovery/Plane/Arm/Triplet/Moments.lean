module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! Matrix coefficients identify the error of an algebraic approximant with its L² error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Triplet

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {H Ω A B I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [Fintype I]

def productSum {n : ℕ} (u : Fin n → A → ℂ) (v : Fin n → B → ℂ) (x : A × B) : ℂ :=
  ∑ k, u k x.1 * v k x.2

/-- The same operator realizes both the product multiplier and its squared norm. -/
structure Moments (D : VonNeumannAlgebra H) (ξ : I → H) (π : Ω → A × B) (μ : Measure Ω)
    (g : I → Ω → ℂ) : Prop where
  gram : ∀ i j, ⟪ξ i,ξ j⟫_ℂ = ∫ ω, conj (g i ω) * g j ω ∂μ
  product : ∀ (n : ℕ) (u : Fin n → A → ℂ) (v : Fin n → B → ℂ),
    (∀ k, Measurable (u k) ∧ ∃ C : ℝ, ∀ a, ‖u k a‖ ≤ C) →
    (∀ k, Measurable (v k) ∧ ∃ C : ℝ, ∀ b, ‖v k b‖ ≤ C) →
    ∃ R : D, (∀ i j, ⟪ξ i,R.val (ξ j)⟫_ℂ =
      ∫ ω, conj (g i ω) * productSum u v (π ω) * g j ω ∂μ) ∧
      (∀ i j, ⟪ξ i,((star R.val)*R.val) (ξ j)⟫_ℂ =
        ∫ ω, conj (g i ω) * (‖productSum u v (π ω)‖ ^ 2 : ℝ) * g j ω ∂μ)

private theorem product_measurable {n : ℕ} {u : Fin n → A → ℂ} {v : Fin n → B → ℂ}
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) :
    Measurable (productSum u v) :=
  Finset.measurable_fun_sum _ fun k _ => ((hu k).comp measurable_fst).mul ((hv k).comp measurable_snd)

omit [MeasurableSpace A] [MeasurableSpace B] in
private theorem product_bounded {n : ℕ} {u : Fin n → A → ℂ} {v : Fin n → B → ℂ}
    (hu : ∀ k, ∃ C : ℝ, ∀ a, ‖u k a‖ ≤ C) (hv : ∀ k, ∃ C : ℝ, ∀ b, ‖v k b‖ ≤ C) :
    ∃ C : ℝ, ∀ p, ‖productSum u v p‖ ≤ C := by
  choose C hC using hu
  choose E hE using hv
  refine ⟨∑ k, C k * E k,fun p => (norm_sum_le ..).trans ?_⟩
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hC k p.1) (hE k p.2) (norm_nonneg _) ((norm_nonneg _).trans (hC k p.1))

variable {D : VonNeumannAlgebra H} {ξ : I → H} {π : Ω → A × B} {μ : Measure Ω} {g : I → Ω → ℂ}

set_option maxHeartbeats 700000 in
theorem Moments.test (ht : Moments D ξ π μ g) (hπ : Measurable π) (hg : ∀ j, MemLp (g j) 2 μ)
    (c : I → ℂ) (i : I) {n : ℕ} (u : Fin n → A → ℂ) (v : Fin n → B → ℂ)
    (hu : ∀ k, Measurable (u k) ∧ ∃ C : ℝ, ∀ a, ‖u k a‖ ≤ C)
    (hv : ∀ k, Measurable (v k) ∧ ∃ C : ℝ, ∀ b, ‖v k b‖ ≤ C) :
    ∃ R : D, ‖ξ i - R.val (∑ j, c j • ξ j)‖ₑ =
      eLpNorm (fun ω => g i ω - productSum u v (π ω) * combine c g ω) 2 μ := by
  obtain ⟨R,hR,hR₂⟩ := ht.product n u v hu hv
  let G (j : I) := (hg j).toLp (g j)
  have hG (j : I) : ⇑(G j) =ᵐ[μ] g j := (hg j).coeFn_toLp
  let p := productSum u v ∘ π
  have hp : Measurable p := (product_measurable (fun k => (hu k).1) (fun k => (hv k).1)).comp hπ
  obtain ⟨C,hC⟩ := product_bounded (fun k => (hu k).2) (fun k => (hv k).2)
  have hpB : ∃ C : ℝ, ∀ ω, ‖p ω‖ ≤ C := ⟨C,fun ω => hC (π ω)⟩
  let P := Product.multiplier μ p hp hpB
  have hP (j : I) : ⇑(P (G j)) =ᵐ[μ] fun ω => p ω * g j ω :=
    (Product.multiplier_ae μ p hp hpB (G j)).trans ((EventuallyEq.rfl : p =ᵐ[μ] p).mul (hG j))
  have hgram (j k : I) : ⟪ξ j,ξ k⟫_ℂ = ⟪G j,G k⟫_ℂ := by
    rw [ht.gram,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG j,hG k] with ω hj hk
    rw [RCLike.inner_apply',hj,hk]
  have hprod (j k : I) : ⟪ξ j,R.val (ξ k)⟫_ℂ = ⟪G j,P (G k)⟫_ℂ := by
    rw [hR,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG j,hP k] with ω hj hk
    rw [RCLike.inner_apply',hj,hk]
    exact mul_assoc _ _ _
  have hprod₂ (j k : I) : ⟪R.val (ξ j),R.val (ξ k)⟫_ℂ = ⟪P (G j),P (G k)⟫_ℂ := by
    rw [← R.val.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪ξ j,(star R.val * R.val) (ξ k)⟫_ℂ = _
    rw [hR₂,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP j,hP k] with ω hj hk
    rw [RCLike.inner_apply',hj,hk,map_mul]
    change conj (g j ω) * (‖p ω‖ ^ 2 : ℝ) * g k ω = _
    rw [Complex.ofReal_pow,← Complex.conj_mul']
    ac_rfl
  let ec := ∑ j, c j • ξ j
  let gc := ∑ j, c j • G j
  have hmix : ⟪ξ i,R.val ec⟫_ℂ = ⟪G i,P gc⟫_ℂ := by
    simp only [ec,gc,map_sum,map_smul,inner_sum,inner_smul_right,hprod]
  have hmix' : ⟪R.val ec,ξ i⟫_ℂ = ⟪P gc,G i⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hmix
  have hsq : ⟪R.val ec,R.val ec⟫_ℂ = ⟪P gc,P gc⟫_ℂ := by
    simp only [ec,gc,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,hprod₂]
  have hd : ⟪ξ i-R.val ec,ξ i-R.val ec⟫_ℂ = ⟪G i-P gc,G i-P gc⟫_ℂ := by
    simp only [inner_sub_left,inner_sub_right,hgram,hmix,hmix',hsq]
  have hdn := congrArg (RCLike.re (K := ℂ)) hd
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hdn
  have hnorm : ‖ξ i-R.val ec‖ = ‖G i-P gc‖ :=
    (le_of_sq_le_sq hdn.le (norm_nonneg _)).antisymm (le_of_sq_le_sq hdn.ge (norm_nonneg _))
  have hc (j : I) : ⇑(c j • G j) =ᵐ[μ] fun ω => c j * g j ω := by
    filter_upwards [Lp.coeFn_smul (c j) (G j),hG j] with ω h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul]
  have hgc : ⇑gc =ᵐ[μ] combine c g := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j • G j),ae_all_iff.mpr hc] with ω h₁ h₂
    rw [h₁,Finset.sum_apply,combine]
    exact Finset.sum_congr rfl fun j _ => h₂ j
  refine ⟨R,?_⟩
  change ‖ξ i-R.val ec‖ₑ = _
  rw [← ofReal_norm,hnorm,ofReal_norm,Lp.eNorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (G i) (P gc),hG i,Product.multiplier_ae μ p hp hpB gc,hgc] with ω h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,h₃,h₄]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Triplet
end
