module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Window

/-! The clock of a short segment: the sites which are read in it lie in few faces, and every
site is read in few phases. See the end of non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {S : Finset Site} {Ω : Type} [MeasurableSpace Ω] {K m R : ℕ} {P : Protocol ↥S K}
  {q : ↥S → Ω → ℝ} {μ : Measure Ω} {step : ↥S × Fin m ≃ Fin K} {Y τ γ c C : ℝ}

theorem face_time (h : Faces P q μ step R Y τ γ c C) (i : Fin K) :
    ((P.site i).val 0 : ℝ) ≤ time step i ∧ time step i < (P.site i).val 0 + 1 := by
  obtain ⟨⟨x, t⟩, rfl⟩ := step.surjective i
  have hm : (0:ℝ) < m := by exact_mod_cast h.positive
  rw [time_step, h.site]
  have hs : (t:ℝ) / m < 1 := (div_lt_one hm).mpr (by exact_mod_cast t.isLt)
  have ht : 0 ≤ (t:ℝ) / m := by positivity
  constructor <;> linarith

theorem face_dist (h : Faces P q μ step R Y τ γ c C) {i₁ i₂ i j : Fin K} {d : ℝ}
    (hd : time step i₂ - time step i₁ ≤ d) (hi : i₁ ≤ i ∧ i ≤ i₂) (hj : i₁ ≤ j ∧ j ≤ i₂) :
    |((P.site j).val 0 : ℝ) - (P.site i).val 0| < d + 1 := by
  obtain ⟨a1, a2⟩ := face_time h i
  obtain ⟨b1, b2⟩ := face_time h j
  have c1 := time_mono h hi.1
  have c2 := time_mono h hi.2
  have c3 := time_mono h hj.1
  have c4 := time_mono h hj.2
  rw [abs_lt]
  constructor <;> linarith

/-- A clock from a width which contains all faces of a set of steps and a bound of the phases. -/
theorem clock_width (h : Faces P q μ step R Y τ γ c C) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hc : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (I : Finset (Fin K)) {v M u : ℝ}
    (hv : 1/R ≤ v) (hv' : v ≤ 1) (hv0 : 0 ≤ v) (hM : 0 < M)
    (hd : ∀ i ∈ I, ∀ j ∈ I, |((P.site j).val 0 : ℝ) - (P.site i).val 0| ≤ v * R)
    (hJ : ∀ x, ∀ J ⊆ I, (∀ i ∈ J, P.site i = x) → (#J : ℝ) ≤ M)
    (hu : max C 0 * v ^ γ * (M / m) ≤ u) : ∃ A, Attractive P q μ A ∧
      Clock P q μ A I (fun _ => 1) (fun _ => M⁻¹) u := by
  classical
  have hm : (0:ℝ) < m := by exact_mod_cast h.positive
  refine ⟨I.image P.site, ⟨fun x _ y _ k ξ => hc k x y ξ, fun x _ i ξ => hc i.val x _ ξ⟩,
    fun i hi => mem_image_of_mem _ hi, fun _ _ => one_pos, fun _ _ => inv_pos.mpr hM,
    fun x _ J hJI hx => ?_, fun i hi ξ => ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hM]
    exact hJ x J hJI hx
  · have h1 := h.row i ξ v hv hv'
    have h2 : ∑ y ∈ I.image P.site, 1 * P.cov q μ i.val (q (P.site i)) (q y) ξ ≤
        ∑ y : ↥S, if |((y.val 0 : ℝ) - (P.site i).val 0)| ≤ v * R then
          P.cov q μ i.val (q (P.site i)) (q y) ξ else 0 := by
      have h3 : ∀ y ∈ I.image P.site, 1 * P.cov q μ i.val (q (P.site i)) (q y) ξ =
          if |((y.val 0 : ℝ) - (P.site i).val 0)| ≤ v * R then
            P.cov q μ i.val (q (P.site i)) (q y) ξ else 0 := fun y hy => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
        rw [one_mul, ite_eq_left (hd i hi j hj)]
      rw [Finset.sum_congr rfl h3]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ?_
      split_ifs
      · exact hc _ _ _ _
      · exact le_rfl
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (P.gain i ξ))
    refine h4.trans ?_
    have h5 : C * τ * v ^ γ ≤ max C 0 * v ^ γ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv0 _)
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ).trans
        (mul_le_of_le_one_right (le_max_right _ _) hτ')
    have h6 := h1.trans h5
    rw [mul_right_comm, ← le_div_iff₀ hm] at h6
    refine h6.trans ?_
    rw [mul_one, ← div_eq_mul_inv, le_div_iff₀ hM]
    refine le_trans (le_of_eq ?_) hu
    ring

/-- The clock of a short segment. -/
theorem segment_clock (h : Faces P q μ step R Y τ γ c C) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hγ : 0 < γ)
    (hc : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (hR : 1 ≤ R) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : 2 * ρ ≤ 1) (hm : 1 ≤ ρ * m) {i₁ i₂ : Fin K} (hd : time step i₂ - time step i₁ ≤ ρ * R)
    {l : ℕ} (hl : i₁.val ≤ l) : ∃ A χ, Attractive P q μ A ∧
      Clock P q μ A (univ.filter fun i : Fin K => l ≤ i.val ∧ i.val < i₂.val + 1) (fun _ => 1) χ
        (2 * max C 0 * ρ ^ min γ 1) := by
  set I := univ.filter fun i : Fin K => l ≤ i.val ∧ i.val < i₂.val + 1
  have hI (i : Fin K) (hi : i ∈ I) : i₁ ≤ i ∧ i ≤ i₂ := by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hi
    exact ⟨Fin.le_def.mpr (hl.trans h1), Fin.le_def.mpr (by omega)⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast h.positive
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hg0 : 0 < min γ 1 := lt_min hγ one_pos
  have hd0 : 0 ≤ ρ * R := by positivity
  have hp (x : ↥S) (J : Finset (Fin K)) (hJ : J ⊆ I) (hx : ∀ i ∈ J, P.site i = x) :=
    card_phase h hd hd0 x (fun i hi => hI i (hJ hi)) hx
  rcases le_or_gt 1 (ρ * R) with h1 | h1
  · obtain ⟨A, hA⟩ := clock_width (v := 2 * ρ) (M := m) (u := 2 * max C 0 * ρ ^ min γ 1) h hτ hτ' hc I
      (by rw [div_le_iff₀ (by linarith)]; linarith) hρ' (by positivity) hm0
      (fun i hi j hj => (face_dist h hd (hI i hi) (hI j hj)).le.trans (by linarith))
      (fun x J hJ hx => by exact_mod_cast (hp x J hJ hx).2) (by
        rw [div_self hm0.ne', mul_one, mul_comm 2 (max C 0), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC
        refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) hρ' (min_le_left γ 1)).trans ?_
        rw [Real.mul_rpow zero_le_two hρ.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hρ.le _)
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_right γ 1))
    exact ⟨A, _, hA⟩
  · obtain ⟨A, hA⟩ := clock_width (v := 1 / R) (M := m * (ρ * R) + 1)
      (u := 2 * max C 0 * ρ ^ min γ 1) h hτ hτ' hc I le_rfl
      (by rw [div_le_one (by linarith)]; exact hR0) (by positivity) (by positivity)
      (fun i hi j hj => by
        have h2 := face_dist h hd (hI i hi) (hI j hj)
        rw [one_div, inv_mul_cancel₀ (by linarith)]
        have h3 : |(P.site j).val 0 - (P.site i).val 0| < 2 := by
          have h4 : |((P.site j).val 0 : ℝ) - (P.site i).val 0| < 2 := by linarith
          exact_mod_cast h4
        have h5 : |(P.site j).val 0 - (P.site i).val 0| ≤ 1 := by omega
        exact_mod_cast h5)
      (fun x J hJ hx => (hp x J hJ hx).1) (by
        have h2 : (m * (ρ * R) + 1) / m ≤ 2 * (ρ * R) := by
          rw [div_le_iff₀ hm0]
          nlinarith
        have h3 : ((1:ℝ) / R) ^ γ * (ρ * R) ≤ ρ ^ min γ 1 := by
          have h4 : ((1:ℝ) / R) ^ γ ≤ (1 / R) ^ min γ 1 :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity)
              (by rw [div_le_one (by linarith)]; exact hR0) (min_le_left γ 1)
          refine (mul_le_mul_of_nonneg_right h4 hd0).trans ?_
          have h5 : ρ * R = (ρ * R) ^ min γ 1 * (ρ * R) ^ (1 - min γ 1) := by
            rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
          have h6 : (ρ * R) ^ (1 - min γ 1) ≤ 1 :=
            Real.rpow_le_one hd0 h1.le (sub_nonneg.mpr (min_le_right _ _))
          have h7 : ((1:ℝ) / R) ^ min γ 1 * (ρ * R) ^ min γ 1 = ρ ^ min γ 1 := by
            rw [← Real.mul_rpow (by positivity) hd0]
            congr 1
            field_simp
          have h8 := mul_le_of_le_one_right (Real.rpow_nonneg hρ.le (min γ 1)) h6
          rw [← h7] at h8 ⊢
          refine le_trans (le_of_eq ?_) h8
          rw [mul_assoc, ← h5]
        have h9 : 0 ≤ ((1:ℝ) / R) ^ γ := by positivity
        calc _ ≤ max C 0 * (1 / R) ^ γ * (2 * (ρ * R)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * max C 0 * ((1 / R) ^ γ * (ρ * R)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity))
    exact ⟨A, _, hA⟩

/-- The mean square change of a function of the configuration to the end of a short segment. -/
theorem segment_change [IsProbabilityMeasure μ] (hq : Regular q μ)
    (h : Faces P q μ step R Y τ γ c C) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hγ : 0 < γ)
    (hc : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (hR : 1 ≤ R) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : 2 * ρ ≤ 1) (hm : 1 ≤ ρ * m) {i₁ i₂ : Fin K} (hd : time step i₂ - time step i₁ ≤ ρ * R)
    {F : Ω → ℝ} (hF : MemLp F 2 μ) {l : ℕ} (hl : i₁.val ≤ l) (hl' : l ≤ i₂.val + 1)
    (ξ : Record K) : P.cond q μ l (fun ξ _ => (P.cond q μ (i₂.val + 1) (fun _ => F) ξ -
      P.cond q μ l (fun _ => F) ξ) ^ 2) ξ ≤
        4 * (max C 0 + 1) * ρ ^ min γ 1 * P.cond q μ l (fun _ ω => F ω ^ 2) ξ := by
  obtain ⟨A, χ, hA, hcl⟩ := segment_clock h hτ hτ' hγ hc hR hρ hρ' hm hd hl
  have hp : 0 ≤ ρ ^ min γ 1 := Real.rpow_nonneg hρ.le _
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have h1 := P.adjoint hq hA hcl (by positivity) hF hl' i₂.isLt ξ
  have h2 : P.cov q μ l F F ξ ≤ P.cond q μ l (fun _ ω => F ω ^ 2) ξ := by
    simp only [Protocol.cov, ← sq]
    exact sub_le_self _ (sq_nonneg _)
  have h3 : 0 ≤ P.cond q μ l (fun _ ω => F ω ^ 2) ξ := P.cond_nonneg hq fun _ _ => sq_nonneg _
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ h3
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
