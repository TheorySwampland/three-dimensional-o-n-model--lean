module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The signed and unsigned readings use one common outer density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Report

local notation "Ω" => SpinConfiguration 2

variable {A s t : ℕ} {C D : ℝ} {X : Observable}
  {π : ProbabilityMeasure (Pattern 2 (annulus A s))} {ν : ProbabilityMeasure Ω}

private theorem prediction_one : prediction (fun _ : Ω => (1:ℝ)) t = 1 := by
  simp only [prediction, ← integral_patternLaw, integral_const, probReal_univ, one_smul, abs_one]

private theorem positive_inner (hi : InnerBound A s t C) (hA : 1 ≤ A) (ht : 0 < t)
    (hts : t ≤ s) (hc : 0 ≤ C) :
    ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (shell s : Set Site) ∧
      (∀ σ, 0 ≤ F σ) ∧ (∀ σ, |F σ| ≤ C) ∧
      ∀ H, IsBoundedObservable H → DependsOn H (↑(box (4*A*s) \ box s) : Set Site) →
        (∫ σ, H σ ∂(freeCube (A*s)).toMeasure) =
          ∫ σ, F σ*H σ ∂(freeLaw (annulus A s)).toMeasure := by
  obtain ⟨F,hF,hFs,hFb,hFrep⟩ := hi.weight hA ht hts hc
    (.of_continuous continuous_const : IsBoundedObservable (fun _ : Ω => 1))
    (show DependsOn (fun _ : Ω => (1:ℝ)) (box t : Set Site) from fun _ _ _ => rfl)
  rw [prediction_one,mul_one] at hFb
  let P := (freeLaw (annulus A s)).toMeasure
  let U : Observable := fun σ => max 0 (-F σ)
  have hU0 (σ : Ω) : 0 ≤ U σ := le_max_left ..
  have hUm : Measurable U := measurable_const.max hF.1.neg
  have hUb : IsBoundedObservable U := by
    refine ⟨hUm,C,fun σ => ?_⟩
    rw [abs_of_nonneg (hU0 σ)]
    exact max_le hc (neg_le_abs _ |>.trans (hFb σ))
  have hUs : DependsOn U (shell s : Set Site) :=
    fun _ _ h => congrArg (fun x : ℝ => max 0 (-x)) (hFs h)
  have hsub : shell s ⊆ box (4*A*s) \ box s :=
    Finset.sdiff_subset_sdiff (Cut.box_subset (Nat.mul_le_mul_right s (by omega))) (Finset.Subset.refl _)
  have he := hFrep U hUb (hUs.mono (Finset.coe_subset.mpr hsub))
  simp only [one_mul] at he
  have hneg : (∫ σ, F σ*U σ ∂P) = -(∫ σ, U σ*U σ ∂P) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    by_cases h : 0 ≤ F σ
    · simp [U,max_eq_left (neg_nonpos.mpr h)]
    · simp [U,max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]
  have hnon : 0 ≤ ∫ σ, U σ ∂(freeCube (A*s)).toMeasure := integral_nonneg hU0
  have hz : (∫ σ, U σ*U σ ∂P) = 0 := by
    change _ = ∫ σ, F σ * U σ ∂P at he
    exact le_antisymm (by linarith only [he,hneg,hnon])
      (integral_nonneg fun σ => mul_self_nonneg _)
  let Fplus : Observable := fun σ => max 0 (F σ)
  have hpos (σ : Ω) : 0 ≤ Fplus σ := le_max_left ..
  have hbound (σ : Ω) : |Fplus σ| ≤ C := by
    rw [abs_of_nonneg (hpos σ)]
    exact max_le hc ((le_abs_self _).trans (hFb σ))
  have hEq : Fplus =ᵐ[P] F := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun σ => mul_self_nonneg (U σ))
      ((hUb.mul hUb).integrable (freeLaw (annulus A s)))).mp hz] with σ hσ
    have hσ' : U σ*U σ = 0 := hσ
    have h0 : U σ = 0 := (mul_eq_zero.mp hσ').elim id id
    have h : -F σ ≤ 0 := (le_max_right (0:ℝ) _).trans_eq h0
    exact max_eq_right (by linarith only [h])
  refine ⟨Fplus,⟨measurable_const.max hF.1,C,hbound⟩,
    fun _ _ h => congrArg (fun x : ℝ => max 0 x) (hFs h), hpos,hbound,fun H hH hdep => ?_⟩
  simpa only [one_mul] using (hFrep H hH hdep).trans
    (integral_congr_ae (hEq.mono fun σ hσ => congrArg (· * H σ) hσ.symm))

/-- The same far density transports both the signed reading and its reference law. -/
theorem joint (hν : IsFreeBoundaryState betaChi ν) (hπ : IsAnnulusLaw A s π)
    (hA : 1 ≤ A) (ht : 0 < t) (hts : t ≤ s) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hi : InnerBound A s t C) (ho : OuterBound ν (A*s) D)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) :
    ∃ (f f₀ : Values s → ℝ) (g : Values (A*s) → ℝ),
      Test f (C*prediction X t) ∧ Test f₀ C ∧ Test g D ∧ (∀ u, 0 ≤ f₀ u) ∧
      (∀ v, 0 ≤ g v) ∧
      (∀ H, IsBoundedObservable H → DependsOn H (window A s : Set Site) →
        pairing ν X H = ∫ σ, f (read s σ)*g (read (A*s) σ)*
          H (fillRegion (annulus A s) (exterior 0) σ) ∂π.toMeasure) ∧
      (∀ H, IsBoundedObservable H → DependsOn H (window A s : Set Site) →
        (∫ τ, H τ ∂ν.toMeasure) = ∫ σ, f₀ (read s σ)*g (read (A*s) σ)*
          H (fillRegion (annulus A s) (exterior 0) σ) ∂π.toMeasure) := by
  have hs := ht.trans_le hts
  have hAs := Nat.le_mul_of_pos_left s hA
  obtain ⟨F,hF,hf,hFb,hi'⟩ := hi.weight hA ht hts hc hX hx
  obtain ⟨F₀,hF₀,hf₀,hF₀pos,hF₀b,hi₀⟩ := positive_inner hi hA ht hts hc
  obtain ⟨G,hG,hg,hGpos,hGb,ho'⟩ := ho.weight hν (hs.trans_le hAs) hd
  have hW : window A s ⊆ box (4*A*s) \ box s :=
    Finset.sdiff_subset_sdiff (Cut.box_subset (Nat.mul_le_mul_right s (by omega)))
      (Finset.Subset.refl _)
  have hg' := hg.mono (Finset.coe_subset.mpr ((shell_window hA s).trans hW))
  have assemble {Z : Observable} (hZ : IsBoundedObservable Z)
      (hz : DependsOn Z (box (2*(A*s)) : Set Site))
      {P : Observable} (hP : IsBoundedObservable P) (hp : DependsOn P (shell s : Set Site))
      (he : ∀ H, IsBoundedObservable H → DependsOn H (↑(box (4*A*s) \ box s) : Set Site) →
        (∫ σ, Z σ * H σ ∂(freeCube (A*s)).toMeasure) =
          ∫ σ, P σ * H σ ∂(freeLaw (annulus A s)).toMeasure)
      (H : Observable) (hH : IsBoundedObservable H) (hh : DependsOn H (window A s : Set Site)) :
      pairing ν Z H = ∫ σ, P (inflate (read s σ))*G (inflate (read (A*s) σ))*
        H (fillRegion (annulus A s) (exterior 0) σ) ∂π.toMeasure := by
    have hh' := hh.mono (Finset.coe_subset.mpr (window_box A s))
    have h₁ := ho' _ (hZ.mul hH) fun _ _ hστ => congrArg₂ (· * ·) (hz hστ) (hh' hστ)
    have hh'' := hh.mono (Finset.coe_subset.mpr hW)
    have h₂ := he _ (hH.mul hG) fun _ _ hστ => congrArg₂ (· * ·) (hh'' hστ) (hg' hστ)
    simp only [mul_assoc] at h₁
    refine h₁.trans (h₂.trans ?_)
    rw [annulus_integral hπ (hP.mul (hH.mul hG)).1]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [inflate_read (near_shell hA s) hp,inflate_read (far_shell hA s) hg]
    ring
  refine ⟨F ∘ inflate,F₀ ∘ inflate,G ∘ inflate,
    ⟨hF.1.comp (inflate_measurable s),fun _ => hFb _⟩,
    ⟨hF₀.1.comp (inflate_measurable s),fun _ => hF₀b _⟩,
    ⟨hG.1.comp (inflate_measurable _),fun _ => hGb _⟩,
    fun _ => hF₀pos _,fun _ => hGpos _,?_,?_⟩
  · exact assemble hX (dependsOn_box_mono (by omega) hx) hF hf hi'
  · intro H hH hh
    have h := assemble (Z := fun _ => 1) (.of_continuous continuous_const)
      (fun _ _ _ => rfl) hF₀ hf₀ (by simpa only [one_mul] using hi₀) H hH hh
    simpa only [pairing,one_mul,Function.comp_apply] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus
