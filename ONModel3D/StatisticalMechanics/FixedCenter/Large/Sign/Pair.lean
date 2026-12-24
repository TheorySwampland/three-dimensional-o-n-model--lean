module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Limit

/-! The bound by conditional hidden pairs, uniform-phase-diagram/center/sign.md,
(1). The weights outside the support are sent to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MeasureTheory LeeYang PhaseDiagram
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}

omit [Fintype I] [DecidableEq I] in
theorem views_flip (ε : I → ℤˣ) (σ : I → Spin N) : views a (flip a ε σ) = views a σ :=
  funext fun i => PiLp.ext fun k => flip_other ε σ i k.2

/-- The conditional pair may replace two hidden coordinates. -/
theorem mean_pair {H g : (I → Spin N) → ℝ} (hH : Continuous H) (hg : Continuous g)
    (hb : Blind a g) (i j : I) :
    mean H (fun σ => (σ i).val a * (σ j).val a * g σ) = mean H (fun σ => pair a H i j σ * g σ) := by
  let P (σ : I → Spin N) : ℝ := (σ i).val a * (σ j).val a * Real.exp (H σ)
  let W (σ : I → Spin N) : ℝ := Real.exp (H σ)
  have cx (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_apply i).comp continuous_hidden
  have cW : Continuous W := hH.rexp
  have cP : Continuous P := ((cx i).mul (cx j)).mul cW
  have hW (σ) : 0 < average a W σ := average_pos fun _ => Real.exp_pos _
  have hp (σ : I → Spin N) : pair a H i j σ = average a P σ / average a W σ := by
    have h1 : (Fintype.card (I → ℤˣ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero card_pos.ne'
    exact (mul_div_mul_left _ _ h1).symm
  have cp : Continuous (pair a H i j) := by
    rw [funext hp]
    exact (continuous_average cP).div₀ (continuous_average cW) fun σ => (hW σ).ne'
  have bp : Blind a fun σ => pair a H i j σ * g σ := fun ε σ => by
    simp only [hp, blind_average P ε σ, blind_average W ε σ, hb ε σ]
  refine congrArg (· / LeeYang.partition H) ?_
  have h1 := integral_mul_average (a := a) hb hg cP
  have h2 := integral_mul_average (a := a) bp (cp.mul hg) cW
  calc ∫ σ, (σ i).val a * (σ j).val a * g σ * Real.exp (H σ) ∂prior I N
      = ∫ σ, g σ * P σ ∂prior I N :=
        integral_congr_ae (ae_of_all _ fun σ => by simp only [P]; ring)
    _ = ∫ σ, g σ * average a P σ ∂prior I N := h1.symm
    _ = ∫ σ, pair a H i j σ * g σ * average a W σ ∂prior I N :=
        integral_congr_ae (ae_of_all _ fun σ => by
          have := (hW σ).ne'
          simp only [hp]
          field_simp)
    _ = _ := h2

/-- A function of the sites in `S` has no slope at the other sites. -/
theorem slope_eq_zero {S : Finset I} {F : (I → View a) → ℝ}
    (hS : ∀ z w : I → View a, (∀ i ∈ S, z i = w i) → F z = F w) {i : I} (hi : i ∉ S)
    (z : I → View a) : slope F i z = 0 := by
  by_cases hd : DifferentiableAt ℝ F z
  · refine ContinuousLinearMap.ext fun v => ?_
    let l (s : ℝ) : I → View a := z + s • (Pi.single i v : I → View a)
    have h1 : HasDerivAt l (Pi.single i v : I → View a) 0 :=
      (((hasDerivAt_id' (0:ℝ)).smul_const _).const_add z).congr_deriv (one_smul ℝ _)
    have h0 : l 0 = z := by simp [l]
    have h2 := HasFDerivAt.comp_hasDerivAt (f := l) (l := F) (l' := fderiv ℝ F z) (0:ℝ)
      (by rw [h0]; exact hd.hasFDerivAt) h1
    have h3 : F ∘ l = fun _ => F z := funext fun s => hS _ _ fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [l, hji]
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const (0:ℝ) (F z))
  · rw [slope, fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.zero_comp]

/-- All tables exist for the hidden couplings of a model. -/
def Tabled (M : Model I E a) : Prop := ∀ c : I → ℝ, (∀ i, 0 < c i) → Nonempty (Table M.table c)

theorem continuous_slope_norm {F : (I → View a) → ℝ} (hF : IsSmooth F) (i : I) :
    Continuous fun σ : I → Spin N => ‖slope F i (views a σ)‖ ^ 2 := by
  simp only [norm_functional_sq]
  exact continuous_finsetSum _ fun k _ => (continuous_slope hF i _).pow 2

omit [Fintype I] in
theorem blind_slope (F : (I → View a) → ℝ) (i : I) :
    Blind (N := N) a fun σ => ‖slope F i (views a σ)‖ ^ 2 := fun ε σ => by
  simp only [views_flip]

/-- The pair bound before conditioning. -/
theorem covariance_le_moment (hab : a ≠ b) (M : Model I E a) (hT : Tabled M) (S : Finset I)
    {F : (I → View a) → ℝ} (hF : IsSmooth F)
    (hS : ∀ z w : I → View a, (∀ i ∈ S, z i = w i) → F z = F w) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 < r i) :
    covariance M.action (fun σ => F (views a σ)) (fun σ => F (views a σ)) ≤
      ∑ i ∈ S, ∑ j ∈ S, r j / r i * mean M.action (fun σ => (σ i).val a * (σ j).val a *
        ‖slope F i (views a σ)‖ ^ 2) := by
  let Q (i j : I) : ℝ := mean M.action (fun σ => (σ i).val a * (σ j).val a *
        ‖slope F i (views a σ)‖ ^ 2)
  let X := ∑ i ∈ S, ∑ j ∈ S, r j / r i * Q i j
  let Y := ∑ i ∈ S, ∑ j ∈ Sᶜ, (r i)⁻¹ * Q i j
  have hA := continuous_action M
  have cx (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_apply i).comp continuous_hidden
  have key (η : ℝ) (hη : 0 < η) : covariance M.action (fun σ => F (views a σ))
      (fun σ => F (views a σ)) ≤ X + η * Y := by
    let c (i : I) : ℝ := if i ∈ S then r i else η
    have hc (i) : 0 < c i := by
      by_cases hi : i ∈ S
      · simp only [c, hi, ite_true]
        exact hr i hi
      · simp only [c, hi, ite_false]
        exact hη
    obtain ⟨T⟩ := hT c hc
    refine (covariance_smooth hab M hc T hF).trans (le_of_eq ?_)
    have h1 (i : I) : mean M.action (fun σ => (σ i).val a * load c (hidden a σ) *
        ‖slope F i (views a σ)‖ ^ 2) = ∑ j, c j * Q i j := by
      have h2 (j : I) : Integrable (fun σ : I → Spin N => c j * ((σ i).val a * (σ j).val a *
          ‖slope F i (views a σ)‖ ^ 2 * Real.exp (M.action σ))) (prior I N) :=
        (integrable_of_continuous ((((cx i).mul (cx j)).mul (continuous_slope_norm hF i)).mul
          hA.rexp)).const_mul _
      simp only [Q, mean, ← mul_div_assoc, ← integral_const_mul]
      rw [← Finset.sum_div, ← integral_finsetSum _ fun j _ => h2 j]
      refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
      simp only [load, hidden, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h1]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · simp only [X, Y, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_sum_compl S]
      have hci : c i = r i := by simp only [c, hi, ite_true]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_)
        (Finset.sum_congr rfl fun j hj => ?_)
      · have hcj : c j = r j := by simp only [c, hj, ite_true]
        rw [hci, hcj]
        ring
      · have hcj : c j = η := by simp only [c, Finset.mem_compl.mp hj, ite_false]
        rw [hci, hcj]
        ring
    · intro i _ hi
      have h3 (j : I) : Q i j = 0 := by
        simp only [Q, slope_eq_zero hS hi, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        simp [mean]
      simp [h3]
  have ht : Tendsto (fun η : ℝ => X + η * Y) (𝓝[>] 0) (𝓝 X) := by
    have h1 : Continuous fun η : ℝ => X + η * Y := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact key η hη

/-- Equation (1) of center/sign.md. -/
theorem pairBound (hN : 2 ≤ N.val) (M : Model I E a) (hT : Tabled M) : PairBound M := by
  intro S F hF hS r hr
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨b, hb⟩ := exists_ne a
  refine (covariance_le_moment hb.symm M hT S hF hS r hr).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mean_pair (continuous_action M) (continuous_slope_norm hF i) (blind_slope F i)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
