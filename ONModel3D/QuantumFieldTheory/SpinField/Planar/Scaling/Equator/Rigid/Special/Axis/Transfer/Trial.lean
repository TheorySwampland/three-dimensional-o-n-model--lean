module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

/-! The three inversion partners test the full real span of local words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.WightmanAxiom Complex ClosedSubmodule
open UniqueCFT.Modular UniqueCFT.Entropy.PulseWord.Algebra
open Projection (Inside Comparison Reverses Sector comparison_iff leg optimum_eq optimum_image
  partners phaseFactor score score_eq spacelike_trial symplectic_of_trials trials windows)
open Projection.Inversion (TwoPoint future region)
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointField 2 E (Fin 2)} {Δ C : ℝ} {θ : Conjugation E}

omit [CompleteSpace E] in
theorem trial_sympl_of_future (S : Sector J region H) (ht : TwoPoint J Δ C)
    (hr : J.IsRegular) (hl : J.IsLocal) (had : ∀ i, J.adjoint i = i)
    (hΔ : 0 ≤ Δ) (hθ : Reverses J θ)
    (hy : ∀ y ∈ trials J region, ∀ F, Inside future F →
      (⟪y, phaseFactor Δ • leg J 0 F⟫_ℂ).im = 0)
    (hy' : ∀ y ∈ trials J region, θ.act y ∈ trials J region)
    {y : E} (hyt : y ∈ Submodule.span ℝ (trials J region))
    {x : H} (hx : x ∈ S.space.toClosedSubmodule.symplComp) : (⟪y, S.embed x⟫_ℂ).im = 0 := by
  let L : ClosedSubmodule ℝ E :=
    ⟨(Submodule.span ℝ (trials J region)).topologicalClosure, isClosed_closure⟩
  have hp : closure (Submodule.span ℝ (partners J region future Δ θ) : Set E) ⊆
      (L.symplComp : Set E) := by
    refine closure_minimal ?_ L.symplComp.isClosed
    change Submodule.span ℝ (partners J region future Δ θ) ≤ L.symplComp.toSubmodule
    apply Submodule.span_le.mpr
    rintro z ((⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩) | ⟨f,hf,rfl⟩)
    · exact symplectic_of_trials (L := L) (fun _ h => h) (spacelike_trial hr hl (had 0) hf)
    · exact symplectic_of_trials (L := L) (fun _ h => h) (fun v hv => hy v hv f hf)
    · refine symplectic_of_trials (L := L) (fun _ h => h) fun v hv => ?_
      rw [← θ.twice v, θ.inner_eq, ← inner_conj_symm, conj_im, hy _ (hy' _ hv) f hf, neg_zero]
  have hx' : polar S.space x ∈ closure (windows S.vector region) := by
    rw [S.full]
    exact polar_mem_iff.mp (by rw [polar_twice]; exact hx)
  have he : S.embed x ∈ L.symplComp := by
    rw [← polar_twice S.space x]
    refine closure_minimal ?_ (L.symplComp.isClosed.preimage (S.embed.continuous.comp
      (polar S.space).continuous)) hx'
    rintro _ ⟨f,hf,rfl⟩
    exact hp (S.inverts_of_twoPoint ht hΔ hθ f hf)
  exact mem_symplComp_iff.mp he y (subset_closure hyt)

theorem comparison_of_future_trials {W : JointDistribution 2 (Fin 2)}
    (S : Sector J region H) (ht : TwoPoint J Δ C)
    (hr : J.IsRegular) (hl : J.IsLocal) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hΔ : 0 ≤ Δ) (hθ : Reverses J θ)
    (hy : ∀ y ∈ trials J region, ∀ F, Inside future F →
      (⟪y, phaseFactor Δ • leg J 0 F⟫_ℂ).im = 0)
    (hy' : ∀ y ∈ trials J region, θ.act y ∈ trials J region) : Comparison W Δ C region region := by
  apply (comparison_iff hr had hw ht).mpr
  intro F hF y hyt
  let x := I • S.vector F
  let V := S.embed.toContinuousLinearMap
  have hx : S.embed x = I • leg J 0 F := by
    dsimp only [x]
    rw [map_smul, S.apply F hF]
  have hproj : V.adjoint y ∈ S.space.toClosedSubmodule := by
    rw [← symplComp_symplComp_eq (S := S.space.toClosedSubmodule)]
    refine mem_symplComp_iff.mpr fun z hz => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, conj_im]
    change -(⟪y, S.embed z⟫_ℂ).im = 0
    rw [trial_sympl_of_future S ht hr hl had hΔ hθ hy hy' hyt hz, neg_zero]
  have hV : ‖V.adjoint‖ ≤ 1 :=
    (ContinuousLinearMap.adjoint.norm_map V).trans_le S.embed.norm_toContinuousLinearMap_le
  have hn : ‖V.adjoint y‖ ≤ ‖y‖ :=
    (V.adjoint.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hV)
  rw [← hx, ← S.image, optimum_image, optimum_eq x S.full]
  calc
    score (S.embed x) y ≤ score x (V.adjoint y) := by
      rw [score, score, inner_real_eq_re_inner, inner_real_eq_re_inner,
        ContinuousLinearMap.adjoint_inner_right]
      exact sub_le_sub_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn) _
    _ ≤ ‖proj S.space.toClosedSubmodule x‖ ^ 2 := by
      rw [score_eq x hproj]
      exact sub_le_self _ (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
