module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Twofold
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Starred
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Real

/-! The two Cauchy inequalities of endpoint.md between the averages of the two-point and the
three-point words, with the single mark at the smallest and at the largest scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ}

/-- The Cauchy inequality in normalized form. -/
theorem real_cauchy {α A B X Y P M T e c : ℝ} (hA : 0 < A) (hα : A ≤ α) (hB : α ≤ B) (hX : 0 ≤ X)
    (hXc : X ≤ c) (hYc : |Y| ≤ c) (hT0 : 0 ≤ T) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hP : α ^ 2 * X - e ≤ P) (hM : M ≤ α + e) (hT : T ≤ α ^ 3 * Y + e) (h : P ^ 2 ≤ M * T) :
    X ^ 2 ≤ Y + (B + B ^ 3 * c + 2 + 2 * B ^ 2 * c) / A ^ 4 * e := by
  have h0 : 0 < α := hA.trans_le hα
  have hc : 0 ≤ c := hX.trans hXc
  have hB0 : 0 ≤ B := h0.le.trans hB
  have h1 : α ^ 4 * X ^ 2 ≤ α ^ 4 * Y + (B + B ^ 3 * c + 2 + 2 * B ^ 2 * c) * e := by
    have h2 : (α ^ 2 * X - e) ^ 2 ≤ (α + e) * (α ^ 3 * Y + e) + e ^ 2 := by
      have h3 : 0 ≤ (α + e) * (α ^ 3 * Y + e) := mul_nonneg (by linarith) (hT0.trans hT)
      rcases le_or_gt 0 (α ^ 2 * X - e) with h4 | h4
      · have h5 : (α ^ 2 * X - e) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ h4 hP 2
        have h6 : M * T ≤ (α + e) * (α ^ 3 * Y + e) := mul_le_mul hM hT hT0 (by linarith)
        nlinarith [sq_nonneg e]
      · have h5 : (α ^ 2 * X - e) ^ 2 ≤ e ^ 2 := by
          rw [sq_le_sq,abs_of_neg h4,abs_of_nonneg he]
          nlinarith [mul_nonneg (sq_nonneg α) hX]
        linarith
    have h3 : α ^ 2 * X ≤ B ^ 2 * c := by gcongr
    have h4 : α ^ 3 * Y ≤ B ^ 3 * c := by
      calc α ^ 3 * Y ≤ α ^ 3 * |Y| := by gcongr; exact le_abs_self Y
        _ ≤ _ := by gcongr
    have h5 : e ^ 2 ≤ e := by nlinarith
    have h6 : α * e ≤ B * e := by gcongr
    have h7 : e * (α ^ 3 * Y) ≤ e * (B ^ 3 * c) := by gcongr
    have h8 : e * (α ^ 2 * X) ≤ e * (B ^ 2 * c) := by gcongr
    nlinarith
  have h2 : 0 < A ^ 4 := by positivity
  have h3 : A ^ 4 ≤ α ^ 4 := pow_le_pow_left₀ hA.le hα 4
  have h4 : 0 ≤ (B + B ^ 3 * c + 2 + 2 * B ^ 2 * c) * e := by positivity
  have h5 : α ^ 4 * (X ^ 2 - Y) ≤ (B + B ^ 3 * c + 2 + 2 * B ^ 2 * c) * e := by linarith
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ h2]
  rcases le_or_gt 0 (X ^ 2 - Y) with h6 | h6
  · nlinarith
  · nlinarith

theorem swayed_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ᶠ R in atTop, (∀ k, |swayed i j ν L ε (stair q₀ κ δ n) R k| ≤ C) ∧
        ∀ k l, k ≠ l → |swept i j ν L ε (stair q₀ κ δ n) R k l| ≤ C := by
  obtain ⟨C₁,hC₁,h1⟩ := posed_link h hij hf
  obtain ⟨C₂,hC₂,h2⟩ := posed_fork h hij hf
  refine ⟨C₁ + C₂ + 1,by positivity,fun q₀ b κ δ ε L n hS => ?_⟩
  have hgood := hS.steps.good n
  obtain ⟨M,hM,hu⟩ := sway_uniform h hij hf hS.pos L
  obtain ⟨M',hM',hu'⟩ := sweep_uniform h hij hf hS.pos L
  have mk (k : Fin n) : Measurable fun q : Fin n → Space => q k := measurable_pi_apply k
  refine (eventually_all.mpr fun k => ?_).and (eventually_all.mpr fun k => eventually_all.mpr fun l => ?_)
  · have h3 := expect_le (P := stair q₀ κ δ n) (S := {q | Stepped q₀ b κ δ q})
      (F := fun R q => |sway i j ν L ε R 0 (q k)|) (G := fun _ _ => C₁) (M := M) (M' := C₁) hgood
      (fun R => (measurable_sway L ε R measurable_const (mk k)).abs) (fun _ => measurable_const)
      (hu.mono fun R hR q hq => by rw [abs_abs]; exact hR _ _ (hS.wide hq (origin_nodup k)))
      (.of_forall fun R q _ => (abs_of_pos hC₁).le) (fun q hq η hη =>
        (h1 _ _ ε L hS.pos (hS.posed hq (origin_nodup k))).mono fun R hR => hR.trans (by linarith)) one_pos
    refine h3.mono fun R hR => abs_integral_le_integral_abs.trans (hR.trans ?_)
    simp only [integral_const,probReal_univ,one_smul]
    linarith
  · by_cases hkl : k = l
    · exact .of_forall fun R h => absurd hkl h
    · have h3 := expect_le (P := stair q₀ κ δ n) (S := {q | Stepped q₀ b κ δ q})
        (F := fun R q => |sweep i j ν L ε R 0 (q k) (q l)|) (G := fun _ _ => C₂) (M := M') (M' := C₂) hgood
        (fun R => (measurable_sweep L ε R measurable_const (mk k) (mk l)).abs) (fun _ => measurable_const)
        (hu'.mono fun R hR q hq => by rw [abs_abs]; exact hR _ _ _ (hS.wide hq (origin_two_nodup hkl)))
        (.of_forall fun R q _ => (abs_of_pos hC₂).le) (fun q hq η hη =>
          (h2 _ _ _ ε L hS.pos (hS.posed hq (origin_two_nodup hkl))).mono fun R hR =>
            hR.trans (by linarith)) one_pos
      refine h3.mono fun R hR _ => abs_integral_le_integral_abs.trans (hR.trans ?_)
      simp only [integral_const,probReal_univ,one_smul]
      linarith

theorem double_sum_le {p : Fin n → ℝ} {F G : Fin n → Fin n → ℝ} (hp : ∀ k, 0 ≤ p k)
    (h : ∀ k l, p k ≠ 0 → p l ≠ 0 → F k l ≤ G k l) :
    ∑ k, p k * ∑ l, p l * F k l ≤ ∑ k, p k * ∑ l, p l * G k l := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : p k = 0
  · rw [hk,zero_mul,zero_mul]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (hp k)
    by_cases hl : p l = 0
    · rw [hl,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (h k l hk hl) (hp l)

/-- The third moments against the weights. -/
theorem third_sum {p : Fin n → ℝ} {t a c : ℝ} {V : Fin n → Fin n → ℝ} (hp : ∀ k, 0 ≤ p k)
    (h1 : ∑ k, p k ≤ 1) (ht : ∀ k, p k ≤ t) (ht0 : 0 ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c) (r : ℝ) :
    ∑ k, p k * ∑ l, p l * (if k = l then c else r * V k l + a) ≤
      r * ∑ k, ∑ l, (if k ≠ l then p k * p l * V k l else 0) + (a + c * t) := by
  have h0 : 0 ≤ ∑ k, p k := Finset.sum_nonneg fun k _ => hp k
  have e1 (k l : Fin n) : p k * (p l * (if k = l then c else r * V k l + a)) ≤
      r * (if k ≠ l then p k * p l * V k l else 0) + (a * (p k * p l) + (if k = l then c * t * p k else 0)) := by
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true,ne_eq,not_true_eq_false,ite_false,mul_zero,zero_add]
      have h2 : p k * (p k * c) ≤ c * t * p k := by
        calc _ = c * p k * p k := by ring
          _ ≤ c * t * p k := by
            have := hp k
            gcongr
            exact ht k
      have h3 : 0 ≤ a * (p k * p k) := mul_nonneg ha (mul_nonneg (hp k) (hp k))
      linarith
    · simp only [hkl,ite_false,ne_eq,not_false_eq_true,ite_true,add_zero]
      exact le_of_eq (by ring)
  calc _ = ∑ k, ∑ l, p k * (p l * (if k = l then c else r * V k l + a)) :=
        Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    _ ≤ ∑ k, ∑ l, (r * (if k ≠ l then p k * p l * V k l else 0) +
          (a * (p k * p l) + (if k = l then c * t * p k else 0))) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => e1 k l
    _ = r * ∑ k, ∑ l, (if k ≠ l then p k * p l * V k l else 0) +
          (a * ((∑ k, p k) * ∑ k, p k) + c * t * ∑ k, p k) := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
        rw [Finset.sum_mul]
    _ ≤ _ := by
        have h2 : (∑ k, p k) * ∑ k, p k ≤ 1 * 1 := mul_le_mul h1 h1 h0 zero_le_one
        have h4 : a * ((∑ k, p k) * ∑ k, p k) ≤ a * (1 * 1) := by gcongr
        have h5 : c * t * ∑ k, p k ≤ c * t * 1 := by gcongr
        linarith

/-- The Cauchy inequality for a single mark `s` and weights `p` on the other marks, when the
three-point word of `s` with two other marks has the limit `V`. -/
theorem settle (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) {K c₀ : ℝ}
    (hK : 0 < K) (hc₀ : 0 < c₀) : ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ),
      Staged q₀ b κ δ ε L n → ∀ (s : Fin n) (p : Fin n → ℝ) (t : ℝ), (∀ k, 0 ≤ p k) → ∑ k, p k ≤ 1 →
        (∀ k, p k ≤ t) → 0 ≤ t → (∀ k, p k ≠ 0 → s ≠ k ∧ (k : ℕ) ≠ 0) → ∀ V : ℕ → Fin n → Fin n → ℝ,
        (∀ᶠ R in atTop, ∀ k l, p k ≠ 0 → p l ≠ 0 → k ≠ l → |V R k l| ≤ c₀) →
        (∀ k l, p k ≠ 0 → p l ≠ 0 → k ≠ l → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
          ∫ w, tripleWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod
            ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) ≤
              coefficient i j ν R ^ 3 * V R k l + K * δ + η) → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
          (∑ k, p k * |swayed i j ν L ε (stair q₀ κ δ n) R (min s k)|) ^ 2 ≤
            ∑ k, ∑ l, (if k ≠ l then p k * p l * V R k l else 0) + C * (δ + t + η) := by
  obtain ⟨C₀,hC₀,h0⟩ := swayed_bound h hij hf
  obtain ⟨C₁,hC₁,h1⟩ := pair_mean h hij hf
  obtain ⟨C₃,hC₃,h3⟩ := twin_mean h hij hf
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  have hB : 0 < B := by
    obtain ⟨R,h3,h4⟩ := hp.exists
    linarith
  let c := C₀ + c₀
  let E := C₁ + K + 2 * B + C₃ + 1
  let F := (B + B ^ 3 * c + 2 + 2 * B ^ 2 * c) / A ^ 4
  have hc : 0 < c := by positivity
  have hE : 0 < E := by positivity
  have hF : 0 < F := by positivity
  refine ⟨E * (F + c ^ 2 + c),by positivity,
    fun q₀ b κ δ ε L n hS s p t hp0 hp1 hpt ht0 hps V hV hT η hη => ?_⟩
  have hδ := hS.steps.pos
  have e1 : ∀ᶠ R in atTop, ∀ k, p k ≠ 0 → coefficient i j ν R ^ 2 *
      |swayed i j ν L ε (stair q₀ κ δ n) R (min s k)| - C₁ * δ - η ≤
        ∫ w, pairWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k) :=
    eventually_all.mpr fun k => by
      by_cases hk : p k = 0
      · exact .of_forall fun R h => absurd hk h
      · exact (h1 q₀ b κ δ ε L n hS s k (hps k hk).1 η hη).mono fun R hR _ => hR
  have e2 : ∀ᶠ R in atTop, ∀ k l, p k ≠ 0 → p l ≠ 0 → ∫ w, tripleWeight i j ν R b w
      ∂(shellLaw q₀ κ δ s).prod ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) ≤
        if k = l then C₃ else coefficient i j ν R ^ 3 * V R k l + (K * δ + η) :=
    eventually_all.mpr fun k => eventually_all.mpr fun l => by
      by_cases hk : p k = 0
      · exact .of_forall fun R h => absurd hk h
      by_cases hl : p l = 0
      · exact .of_forall fun R _ h => absurd hl h
      by_cases hkl : k = l
      · subst hkl
        simp only [ite_true]
        exact (h3 q₀ b κ δ ε L n hS s k (hps k hk).1 (hps k hk).2).mono fun R hR _ _ => hR
      · simp only [hkl,ite_false]
        exact (hT k l hk hl hkl η hη).mono fun R hR _ _ => by linarith
  filter_upwards [h0 q₀ b κ δ ε L n hS,hV,hp,mass_mean h hij hf hS s hη,e1,e2,eventually_ge_atTop 1]
    with R g0 gV gp gm g1 g2 hR
  have hα := hA.trans_le gp.1
  set α := coefficient i j ν R
  let S (k : Fin n) : ℝ := |swayed i j ν L ε (stair q₀ κ δ n) R (min s k)|
  let X := ∑ k, p k * S k
  let Y := ∑ k, ∑ l, (if k ≠ l then p k * p l * V R k l else 0)
  have hS0 (k : Fin n) : 0 ≤ S k := abs_nonneg _
  have hp2 : 0 ≤ ∑ k, p k := Finset.sum_nonneg fun k _ => hp0 k
  have X0 : 0 ≤ X := Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (hS0 k)
  have X1 : X ≤ c := by
    calc X ≤ ∑ k, p k * C₀ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (g0.1 _) (hp0 k)
      _ = (∑ k, p k) * C₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * C₀ := by gcongr
      _ ≤ c := by simp only [c]; linarith
  have Y1 : |Y| ≤ c := by
    calc |Y| ≤ ∑ k, ∑ l, p k * p l * c₀ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ => by
              have hkl0 : 0 ≤ p k * p l := mul_nonneg (hp0 k) (hp0 l)
              split_ifs with hkl
              · by_cases hk : p k = 0
                · rw [hk]; simp
                by_cases hl : p l = 0
                · rw [hl]; simp
                rw [abs_mul,abs_of_nonneg hkl0]
                exact mul_le_mul_of_nonneg_left (gV k l hk hl hkl) hkl0
              · rw [abs_zero]
                positivity))
      _ = (∑ k, p k) * (∑ k, p k) * c₀ := by
          simp only [← Finset.sum_mul,← Finset.mul_sum]
      _ ≤ 1 * 1 * c₀ := by gcongr
      _ ≤ c := by simp only [c]; linarith
  let e := E * (δ + t + η)
  have he0 : 0 ≤ e := by positivity
  have hfin : X ^ 2 ≤ Y + (F + c ^ 2 + c) * e := by
    rcases le_or_gt e 1 with he1 | he1
    · let P := ∑ k, p k * ∫ w, pairWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k)
      let T := ∑ k, p k * ∑ l, p l * ∫ w, tripleWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod
        ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l))
      have k1 := averaged_cauchy (n := n) hS.steps h hij hp0 hR s
      have T0 : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (Finset.sum_nonneg fun l _ =>
        mul_nonneg (hp0 l) (integral_nonneg fun w => mul_nonneg (by positivity)
          (cost_nonneg h hij R 0 b _ _ _)))
      have T1 : T ≤ α ^ 3 * Y + e := by
        refine (double_sum_le hp0 g2).trans ((third_sum hp0 hp1 hpt ht0 (by positivity) hC₃.le _).trans ?_)
        have : K * δ + η + C₃ * t ≤ e := by
          simp only [e,E]
          nlinarith [mul_pos hC₁ hδ,mul_pos hB hδ,mul_nonneg hC₁.le ht0,mul_nonneg hB.le ht0,
            mul_nonneg hK.le ht0,mul_pos hC₁ hη,mul_pos hB hη,mul_pos hK hη,mul_pos hC₃ hη,mul_pos hC₃ hδ]
        linarith
      have P1 : α ^ 2 * X - e ≤ P := by
        have k2 : ∑ k, p k * (α ^ 2 * S k - C₁ * δ - η) ≤ P := Finset.sum_le_sum fun k _ => by
          by_cases hk : p k = 0
          · rw [hk,zero_mul,zero_mul]
          · exact mul_le_mul_of_nonneg_left (g1 k hk) (hp0 k)
        have k3 : ∑ k, p k * (α ^ 2 * S k - C₁ * δ - η) = α ^ 2 * X - (C₁ * δ + η) * ∑ k, p k := by
          simp only [X,Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        have k4 : (C₁ * δ + η) * ∑ k, p k ≤ (C₁ * δ + η) * 1 := by gcongr
        have : C₁ * δ + η ≤ e := by
          simp only [e,E]
          nlinarith [mul_pos hK hδ,mul_pos hB hδ,mul_nonneg hC₁.le ht0,mul_nonneg hB.le ht0,
            mul_nonneg hK.le ht0,mul_pos hC₁ hη,mul_pos hB hη,mul_pos hK hη,mul_pos hC₃ hη,mul_pos hC₃ hδ,
            mul_nonneg hC₃.le ht0]
        linarith
      have M1 : ∫ x, massWeight i j ν R b x ∂shellLaw q₀ κ δ s ≤ α + e := by
        have k5 : α * (2 * δ) ≤ B * (2 * δ) := by gcongr; exact gp.2
        have : 2 * B * δ + η ≤ e := by
          simp only [e,E]
          nlinarith [mul_pos hK hδ,mul_pos hC₁ hδ,mul_nonneg hC₁.le ht0,mul_nonneg hB.le ht0,
            mul_nonneg hK.le ht0,mul_pos hC₁ hη,mul_pos hB hη,mul_pos hK hη,mul_pos hC₃ hη,mul_pos hC₃ hδ,
            mul_nonneg hC₃.le ht0]
        linarith
      have k6 := real_cauchy hA gp.1 gp.2 X0 X1 Y1 T0 he0 he1 P1 M1 T1 k1
      have k7 : 0 ≤ (c ^ 2 + c) * e := by positivity
      change X ^ 2 ≤ Y + F * e at k6
      linarith
    · have k1 : X ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ X0 X1 2
      have k2 := (abs_le.mp Y1).1
      have k3 : (c ^ 2 + c) * 1 ≤ (c ^ 2 + c) * e := by gcongr
      have k4 : 0 ≤ F * e := by positivity
      linarith
  change X ^ 2 ≤ Y + E * (F + c ^ 2 + c) * (δ + t + η)
  refine hfin.trans_eq ?_
  simp only [e]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
