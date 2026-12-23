module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Tower

/-! The crossed mass in a ball is bounded by the arms and the crossed mass in a larger ball. Both masses have polynomial lower bounds, so at infinitely many radii neither of them grows by more than a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open scoped ENNReal Topology

/-- The behaviour of the arms and the crossed marks close to the origin. -/
structure Near (F : Field) (t : ℝ) : Prop where
  compare : ∀ a b, Leg t a → Leg t b → 0 < F.J b b 0 → ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ y, y ≠ 0 → ‖y‖ ≤ δ → F.w a 0 y ≤ C*F.w b 0 y
  blow : ∀ b, Leg t b → 0 < F.J b b 0 → ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ y, y ≠ 0 → ‖y‖ ≤ δ → K ≤ F.w b 0 y
  finite : ∀ b, Leg t b → ∃ δ : ℝ, 0 < δ ∧ Finite F b δ
  rotate : ∀ b (Q : Matrix (Fin 3) (Fin 3) ℝ), Q.transpose*Q = 1 → Leg t b →
    Leg t (fun q => b (Q.mulVec q)) → ∀ y, ‖y‖ < t → ‖Q.mulVec y‖ < t →
      F.w (fun q => b (Q.mulVec q)) 0 y = F.w b 0 (Q.mulVec y)

/-- Two monotone functions with polynomial lower bounds are simultaneously doubling at small radii. -/
theorem select {e f : ℝ → ℝ} {c r₀ : ℝ} (hc : 0 < c) (h₀ : 0 < r₀)
    (he : ∀ r s, 0 < r → r ≤ s → s ≤ r₀ → e r ≤ e s) (hf : ∀ r s, 0 < r → r ≤ s → s ≤ r₀ → f r ≤ f s)
    (h₁ : ∀ r, 0 < r → r ≤ r₀ → c*r^3 ≤ e r) (h₂ : ∀ r, 0 < r → r ≤ r₀ → c*r^3 ≤ f r)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ r < ε ∧ 16*r ≤ r₀ ∧ e (16*r) ≤ 16^7*e r ∧ f (16*r) ≤ 16^7*f r := by
  by_contra! hn
  let R := min (r₀) ε
  have hR : 0 < R := lt_min h₀ hε
  let ρ (j : ℕ) := R/16^j
  have hρ (j) : 0 < ρ j := by positivity
  have hρ' (j) : ρ j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  have hs (j) : 16*ρ (j+1) = ρ j := by simp only [ρ,pow_succ]; field_simp
  have pe (r : ℝ) (h₃ : 0 < r) (h₄ : r ≤ r₀) : 0 < e r := (by positivity : 0 < c*r^3).trans_le (h₁ r h₃ h₄)
  have pf (r : ℝ) (h₃ : 0 < r) (h₄ : r ≤ r₀) : 0 < f r := (by positivity : 0 < c*r^3).trans_le (h₂ r h₃ h₄)
  have key (j : ℕ) : (16^7)^j*(e (ρ j)*f (ρ j)) ≤ e (ρ 0)*f (ρ 0) := by
    induction j with
    | zero => rw [pow_zero,one_mul]
    | succ j ih =>
      refine le_trans ?_ ih
      rw [pow_succ,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have k₁ : ρ (j+1) < ε := by
        have := hs j
        linarith only [this,hρ' j,hρ (j+1),min_le_right r₀ ε,hR]
      have k₂ : 16*ρ (j+1) ≤ r₀ := by rw [hs]; exact (hρ' j).trans (min_le_left ..)
      have k₃ : ρ (j+1) ≤ ρ j := by have := hs j; linarith only [this,hρ (j+1)]
      have k₄ : ρ j ≤ r₀ := (hρ' j).trans (min_le_left ..)
      have a₁ := he _ _ (hρ (j+1)) k₃ k₄
      have a₂ := hf _ _ (hρ (j+1)) k₃ k₄
      have a₃ := pe _ (hρ (j+1)) (k₃.trans k₄)
      have a₄ := pf _ (hρ (j+1)) (k₃.trans k₄)
      have hh := hn _ (hρ (j+1)) k₁ k₂
      rw [hs] at hh
      by_cases h₃ : e (ρ j) ≤ 16^7*e (ρ (j+1))
      · have h₄ := hh h₃
        calc _ = e (ρ (j+1))*(16^7*f (ρ (j+1))) := by ring
          _ ≤ _ := mul_le_mul a₁ h₄.le (by positivity) (a₃.le.trans a₁)
      · calc _ = 16^7*e (ρ (j+1))*f (ρ (j+1)) := by ring
          _ ≤ _ := mul_le_mul (not_le.mp h₃).le a₂ a₄.le (a₃.le.trans a₁)
  have low (j : ℕ) : 16^j*(c^2*R^6) ≤ e (ρ 0)*f (ρ 0) := by
    refine le_trans ?_ (key j)
    have k₄ : ρ j ≤ r₀ := (hρ' j).trans (min_le_left ..)
    have := mul_le_mul (h₁ _ (hρ j) k₄) (h₂ _ (hρ j) k₄) (by positivity) (pe _ (hρ j) k₄).le
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ (16^7)^j))
    simp only [ρ]
    rw [← pow_mul,show 7*j = j+j*6 by ring,pow_add,pow_mul]
    field_simp
  have hp : 0 < c^2*R^6 := by positivity
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (e (ρ 0)*f (ρ 0)/(c^2*R^6)) (by norm_num : (1:ℝ) < 16)
  rw [div_lt_iff₀ hp] at hj
  exact absurd (low j) (not_le.mpr hj)

/-- A bound on all annuli is a bound on the punctured ball, and the center has no mass. -/
theorem ball_le {f : Point 2 → ℝ≥0∞} {r : ℝ} {X : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ η : ℝ, 0 < η → η ≤ r → ∫⁻ y in {y | η ≤ ‖y‖ ∧ ‖y‖ ≤ r}, f y ≤ X) :
    ∫⁻ y in closedBall 0 r, f y ≤ X := by
  let S (n : ℕ) : Set (Point 2) := {y | r/((n:ℝ)+1) ≤ ‖y‖ ∧ ‖y‖ ≤ r}
  have hS (n) : MeasurableSet (S n) :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hm : Monotone S := fun m n hmn y hy => ⟨(div_le_div_of_nonneg_left hr.le (by positivity)
    (by gcongr)).trans hy.1,hy.2⟩
  have hU : (closedBall (0:Point 2) r : Set (Point 2)) =ᵐ[volume] ⋃ n, S n := by
    have hae : ∀ᵐ y : Point 2, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    refine hae.mono fun y hy => ⟨fun h₁ => ?_,fun h₁ => ?_⟩
    · obtain ⟨n,hn⟩ := exists_nat_gt (r/‖y‖)
      refine mem_iUnion.mpr ⟨n,?_,mem_closedBall_zero_iff.mp h₁⟩
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (norm_pos_iff.mpr hy)] at hn
      linarith only [hn,norm_nonneg y]
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h₁
      exact mem_closedBall_zero_iff.mpr hn.2
  rw [setLIntegral_congr hU,setLIntegral_iUnion_of_directed _ hm.directed_le]
  exact iSup_le fun n => h _ (by positivity) (div_le_self hr.le (by linarith only [Nat.cast_nonneg (α := ℝ) n]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
