module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Past
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Move

/-! Given one plane, the two closed half-spaces are independent. The layers of
one side are added one at a time, and each new layer reads only the
preceding one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory
open LayerChain CenterPlane

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)} {k : Fin 3}

local notation "𝔼[" F " | " U "]" => MeasureTheory.condExp (observed N U)
  (ProbabilityMeasure.toMeasure μ) F

theorem abs_condExp_le (U : Set Site) (F : C(SpinConfiguration N,ℝ)) :
    ∀ᵐ σ ∂μ.toMeasure, ‖𝔼[⇑F | U] σ‖ ≤ ‖F‖ := by
  simp only [Real.norm_eq_abs]
  exact condExp_abs_le μ.toMeasure (observed N U) fun σ => by
    rw [← Real.norm_eq_abs]
    exact F.norm_coe_le_norm σ

/-- One layer given the whole past reads only the preceding layer. -/
theorem condExp_past (h : Determined β μ) (r : ℤ) {H : C(SpinConfiguration N,ℝ)}
    (hH : OnLevel k (r+1) H) :
    𝔼[⇑H | {y : Site | y k ≤ r}] =ᵐ[μ.toMeasure] 𝔼[⇑H | {y : Site | y k = r}] := by
  have h₀ {G : C(SpinConfiguration N,ℝ)} (hG : OnLevel k 1 G) :
      𝔼[⇑G | {y : Site | y k ≤ 0}] =ᵐ[μ.toMeasure] 𝔼[⇑G | plane k] := by
    refine condExp_eq_of_tests (integrable G μ) integrable_condExp
      (stronglyMeasurable_condExp.mono (observed_mono fun _ hx => le_of_eq hx)).measurable
      fun T hT => ?_
    have he := integral_past h hT hG
    simp only [mul_sub] at he
    have h₁ : Integrable (fun σ => T σ * G σ) μ.toMeasure := integrable (T*G) μ
    have h₂ : Integrable (fun σ => T σ * 𝔼[⇑G | plane k] σ) μ.toMeasure :=
      integrable_condExp.bdd_mul T.continuous.aestronglyMeasurable (.of_forall T.norm_coe_le_norm)
    have h₃ := sub_eq_zero.mp ((integral_sub h₁ h₂).symm.trans he)
    simpa only [mul_comm] using h₃
  let a : Site := Pi.single k r
  have ha : a k = r := by simp [a]
  let G : C(SpinConfiguration N,ℝ) := H.comp ⟨shift (-a),continuous_shift (-a)⟩
  have hG : OnLevel k 1 G := by
    classical
    obtain ⟨S,hs,hd⟩ := hH
    refine ⟨S.image (-a + ·),fun x hx => ?_,fun σ τ he => hd fun x hx =>
      he (-a + x) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [Pi.add_apply,Pi.neg_apply,ha,hs y hy]
    ring
  have he : (fun σ => G (reindex (Equiv.addLeft a) σ)) = H := by
    funext σ
    exact congrArg H (unshift a σ)
  have hp : MeasurePreserving (reindex (N := N) (Equiv.addLeft a)) μ.toMeasure μ.toMeasure :=
    h.stationary a
  have h₁ := condExp_reindex (Equiv.addLeft a) hp (U := {y : Site | y k ≤ 0})
    (V := {y : Site | y k ≤ r}) (fun x => by simp [ha]) (integrable G μ)
  have h₂ := condExp_reindex (Equiv.addLeft a) hp (U := plane k)
    (V := {y : Site | y k = r}) (fun x => by simp [plane,ha]) (integrable G μ)
  rw [he] at h₁ h₂
  have h₃ : (fun σ => 𝔼[⇑G | {y : Site | y k ≤ 0}] (reindex (Equiv.addLeft a) σ)) =ᵐ[μ.toMeasure]
      fun σ => 𝔼[⇑G | plane k] (reindex (Equiv.addLeft a) σ) :=
    hp.quasiMeasurePreserving.ae (h₀ hG)
  exact h₁.trans (h₃.trans h₂.symm)

/-- A reading of the past, centered given the plane, has zero mean given finitely many layers. -/
theorem condExp_layers (h : Determined β μ) {T : C(SpinConfiguration N,ℝ)}
    (hT : DependsOn (⇑T) {y : Site | y k ≤ 0}) (r : ℕ) :
    𝔼[⇑T - 𝔼[⇑T | plane k] | {y : Site | 0 ≤ y k ∧ y k ≤ r}] =ᵐ[μ.toMeasure] 0 := by
  let Z := ⇑T - 𝔼[⇑T | plane k]
  have hZ : Integrable Z μ.toMeasure := (integrable T μ).sub integrable_condExp
  have hZm : StronglyMeasurable[observed N {y : Site | y k ≤ 0}] Z :=
    (stronglyMeasurable_of_dependsOn hT).sub
      (stronglyMeasurable_condExp.mono (observed_mono fun _ hx => le_of_eq hx))
  induction r with
  | zero =>
    have hs : {y : Site | 0 ≤ y k ∧ y k ≤ (0:ℕ)} = plane k := by
      ext y
      simp only [Set.mem_ofPred_eq,plane,Nat.cast_zero]
      omega
    rw [hs]
    refine (condExp_sub (integrable T μ) integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable (μ := μ.toMeasure) (observed_le N (plane k))
      stronglyMeasurable_condExp integrable_condExp,sub_self]
  | succ r ih =>
    have h₀ : Integrable (0 : SpinConfiguration N → ℝ) μ.toMeasure := integrable_zero ..
    refine condExp_eq_of_tests hZ h₀ (measurable_observed measurable_zero fun _ _ _ => rfl)
      fun G hG => ?_
    simp only [Pi.zero_apply,zero_mul,integral_zero]
    simp only [mul_comm _ (G _)]
    refine integral_union_zero (U := {y : Site | 0 ≤ y k ∧ y k ≤ r}) (V := {y : Site | y k = r+1})
      hZ (fun A hA B hB => ?_) G (hG.mono fun y hy => ?_)
    · have hAZ : Integrable (⇑A * Z) μ.toMeasure :=
        hZ.bdd_mul A.continuous.aestronglyMeasurable (.of_forall A.norm_coe_le_norm)
      suffices h₀ : (∫ σ, B σ * (⇑A * Z) σ ∂μ.toMeasure) = 0 by
        rw [← h₀]
        exact integral_congr_ae (.of_forall fun σ => by simp only [Pi.mul_apply]; ring)
      refine integral_zero_of_cylinder hAZ (fun B' hB' => ?_) B hB
      let b := 𝔼[⇑B' | {y : Site | y k = r}]
      have hb : 𝔼[⇑B' | {y : Site | y k ≤ r}] =ᵐ[μ.toMeasure] b := condExp_past h r hB'
      have hm : StronglyMeasurable[observed N {y : Site | y k ≤ r}] (⇑A * Z) :=
        ((stronglyMeasurable_of_dependsOn hA).mono (observed_mono fun _ hy => hy.2)).mul
          (hZm.mono (observed_mono fun y (hy : y k ≤ 0) =>
            show y k ≤ r from hy.trans (Int.natCast_nonneg r)))
      have hAb : StronglyMeasurable[observed N {y : Site | 0 ≤ y k ∧ y k ≤ r}] (⇑A * b) :=
        (stronglyMeasurable_of_dependsOn hA).mul (stronglyMeasurable_condExp.mono
          (observed_mono fun y (hy : y k = r) => ⟨by omega,hy.le⟩))
      have hbi : Integrable (⇑A * b) μ.toMeasure :=
        integrable_condExp.bdd_mul A.continuous.aestronglyMeasurable (.of_forall A.norm_coe_le_norm)
      have hi : Integrable (Z * (⇑A * b)) μ.toMeasure := by
        refine hZ.mul_bdd (c := ‖A‖ * ‖B'‖) hbi.aestronglyMeasurable ?_
        filter_upwards [abs_condExp_le (μ := μ) {y : Site | y k = r} B'] with σ hσ
        rw [Pi.mul_apply,norm_mul]
        exact mul_le_mul (A.norm_coe_le_norm σ) hσ (norm_nonneg _) (norm_nonneg _)
      calc
        _ = ∫ σ, (𝔼[⇑B' | {y : Site | y k ≤ r}]) σ * (⇑A * Z) σ ∂μ.toMeasure :=
          integral_mul_condExp (integrable B' μ) hm
            (hAZ.bdd_mul B'.continuous.aestronglyMeasurable (.of_forall B'.norm_coe_le_norm))
        _ = ∫ σ, Z σ * (⇑A * b) σ ∂μ.toMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hb] with σ hσ
          rw [hσ]
          simp only [Pi.mul_apply]
          ring
        _ = ∫ σ, (𝔼[Z | {y : Site | 0 ≤ y k ∧ y k ≤ r}]) σ * (⇑A * b) σ ∂μ.toMeasure :=
          integral_mul_condExp hZ hAb hi
        _ = 0 := by
          refine (integral_congr_ae ?_).trans (integral_zero _ _)
          filter_upwards [ih] with σ hσ
          rw [hσ,Pi.zero_apply,zero_mul]
    · simp only [Set.mem_ofPred_eq,Set.mem_union] at hy ⊢
      push_cast at hy
      omega

theorem integral_centered (h : Determined β μ) {T G : C(SpinConfiguration N,ℝ)}
    (hT : DependsOn (⇑T) {y : Site | y k ≤ 0}) (hG : DependsOn (⇑G) {y : Site | 0 ≤ y k}) :
    (∫ σ, G σ * (⇑T - 𝔼[⇑T | plane k]) σ ∂μ.toMeasure) = 0 := by
  have hZ : Integrable (⇑T - 𝔼[⇑T | plane k]) μ.toMeasure :=
    (integrable T μ).sub integrable_condExp
  refine integral_zero_of_cylinder hZ (fun G' hG' => ?_) G hG
  obtain ⟨S,hs,hd⟩ := hG'
  let r := S.sup fun y => (y k).toNat
  have hd' : DependsOn (⇑G') {y : Site | 0 ≤ y k ∧ y k ≤ r} := hd.mono fun y hy =>
    ⟨hs hy,Int.toNat_le.mp (Finset.le_sup (f := fun y : Site => (y k).toNat) hy)⟩
  simp only [mul_comm (G' _)]
  refine (integral_mul_condExp hZ (stronglyMeasurable_of_dependsOn hd')
    (integrable_mul hZ G')).trans ((integral_congr_ae ?_).trans (integral_zero _ _))
  filter_upwards [condExp_layers h hT r] with σ hσ
  rw [hσ,Pi.zero_apply,zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
