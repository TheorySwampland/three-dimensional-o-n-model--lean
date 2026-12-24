module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Stage

/-! A chosen set of arbitrary sites, at most n of them. The separated tuples are paired directly
with the weak leg, so no pads are needed, and the other tuples are read on the whole path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Arm Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive Relative Relative.Weak
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Tuples with a weight at one coordinate. -/
theorem sum_weight_coord {I : Type} [Fintype I] {n : ℕ} (a f : I → ℝ≥0∞) (j : Fin (n+1)) :
    ∑ t : Fin (n+1) → I, (∏ l, a (t l)) * f (t j) = (∑ x, a x * f x) * (∑ x, a x)^n := by
  rw [sum_insert _ j,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.insertNth_apply_same,prod_insert a j y]
  rw [← sum_power,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem lapse_whole {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
    {q r : I → ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1) (u b : I) {n : ℕ} (t : Fin n → I) :
    ENNReal.ofReal (∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law g r u b) ≤
      ∫⁻ h, ∏ j, ENNReal.ofReal (q (t j) - h 0 (t j)) ∂Marked.law g r u b := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_lapse_prod g hr (hrq.trans hq) u b _)
    (Filter.Eventually.of_forall fun h => lapse_product_nonneg r _ h)]
  refine lintegral_mono fun h => ?_
  rw [List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_def]
  rw [ENNReal.ofReal_prod_of_nonneg (f := fun j => lapse r (t j) h) fun j _ => le_max_left _ _]
  refine Finset.prod_le_prod fun j _ => ?_
  unfold lapse
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_max]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hrq _) _)

/-- The price of the separated tuples without pads. -/
def bareCoef (ν : ProbabilityMeasure (SpinConfiguration 2)) (C ω : ℝ) (m n l : ℕ) : ℝ :=
  ω^(m+2) * (C * (72 * Qualification.amplitude ν (l/4))^(m+1) * axial ν l) * (((m:ℝ)+2) * (n:ℝ)^(m+1))

open scoped Classical in
theorem bare (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) {D : ℕ} {C : ℝ} (hD : 0 < D) (hC : 0 < C)
      {Λ : Finset Site} {q r : ↥Λ → ℝ} {Pool P : Set ↥Λ} {Ball : Finset ↥Λ} {u : ↥Λ}
      {τ : ↥Λ → ℝ≥0∞} {φ lam : ↥Λ → ℝ} {ω : ℝ} {l n ic nc : ℕ} {o : Site} (hlam : 0 ≤ lam)
      (hT : ∀ b, τ b ≠ 0 → Paired ν (m+2) D C q Pool b l (lam b)) (hPool : ∀ x ∈ P, x ∈ Pool) :
      0 ≤ r → r ≤ q → q ≤ 1 → 0 < l → 0 ≤ φ → 0 ≤ ω → (∀ x, φ x ≤ ω) → (∀ x ∈ P, x ∈ Ball) →
      (Finset.univ.filter (· ∈ P)).card ≤ n → D*l + 2*l ≤ 2^ic →
      (∀ y ∈ Ball, y.val ∈ block o (ic+nc)) →
      ∑ b, τ b * ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, P.indicator φ (t k)) *
          ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law (freeGraph betaChi_pos.le Λ) r u b) ≤
        (∑ b, τ b * ENNReal.ofReal (lam b)) * (ENNReal.ofReal (bareCoef ν C ω m n l) *
            ∑ x ∈ Ball, ENNReal.ofReal (response (freeGraph betaChi_pos.le Λ) r u x)) +
          ENNReal.ofReal (ω^(m+2)) * ∑ b, τ b * ∫⁻ h, crossing q Ball o ic nc m (h 0)
            ∂Marked.law (freeGraph betaChi_pos.le Λ) r u b := by
  intro hr hrq hq hl hφ hω hφω hball hn hic hblock
  set G := freeGraph betaChi_pos.le Λ
  set A := Finset.univ.filter (· ∈ P)
  set a : ↥Λ → ℝ≥0∞ := fun x => if x ∈ A then 1 else 0
  set c := C * (72 * Qualification.amplitude ν (l/4))^(m+1) * axial ν l
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hC.le (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _))
    (Threshold.axial_nonneg hν l)
  have hres (x : ↥Λ) : 0 ≤ response G r u x := response_nonneg ..
  have hw (x : ↥Λ) : 0 ≤ P.indicator φ x := Set.indicator_nonneg (fun y _ => hφ y) x
  have hint (b : ↥Λ) (t : Fin (m+2) → ↥Λ) : 0 ≤ ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
      ∂Marked.law G r u b := integral_nonneg fun h => lapse_product_nonneg r _ h
  have hb (b : ↥Λ) (hτb : τ b ≠ 0) : ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, P.indicator φ (t k)) *
      ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤
      ENNReal.ofReal (lam b) * (ENNReal.ofReal (bareCoef ν C ω m n l) *
        ∑ x ∈ Ball, ENNReal.ofReal (response G r u x)) + ENNReal.ofReal (ω^(m+2)) * ∫⁻ h, crossing q Ball o ic nc m (h 0) ∂Marked.law G r u b := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (Finset.prod_nonneg fun k _ => hw _) (hint b t)]
    set T := (Fintype.piFinset fun _ : Fin (m+2) => Ball).filter
      (fun t => ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*l) l)
    have hpt (t : Fin (m+2) → ↥Λ) : ENNReal.ofReal ((∏ k, P.indicator φ (t k)) *
        ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤
        ENNReal.ofReal (lam b) * (ENNReal.ofReal (ω^(m+2)*c)) * ∑ j, (∏ k, a (t k)) * ENNReal.ofReal (response G r u (t j)) +
          ENNReal.ofReal (ω^(m+2)) * (if t ∈ T then
            ∫⁻ h, ∏ j, ENNReal.ofReal (q (t j) - h 0 (t j)) ∂Marked.law G r u b else 0) := by
      by_cases hA : ∀ k, t k ∈ P
      · have hpr : ∏ k, P.indicator φ (t k) ≤ ω^(m+2) := by
          calc ∏ k, P.indicator φ (t k) ≤ ∏ _k : Fin (m+2), ω :=
                Finset.prod_le_prod₀ (fun k _ => hw _) fun k _ => by
                  rw [Set.indicator_of_mem (hA k)]; exact hφω _
            _ = ω^(m+2) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        have ha : ∏ k, a (t k) = 1 := Finset.prod_eq_one fun k _ => by
          simp only [a,A,Finset.mem_filter,Finset.mem_univ,true_and,hA k,ite_true]
        by_cases hs : Spaced (List.ofFn fun j => (t j).val) b.val (D*l) l
        · refine le_add_right ?_
          have hp := hT b hτb (w := List.ofFn t) (u := u) hr hrq List.length_ofFn (fun z hz => by
            obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
            exact hPool _ (hA k)) (by rw [List.map_ofFn]; exact hs)
          rw [show m+2-1 = m+1 by omega,List.map_ofFn,List.sum_ofFn] at hp
          simp only [Function.comp_def] at hp
          simp only [ha,one_mul]
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hres _,← ENNReal.ofReal_mul (hlam b),
            ← ENNReal.ofReal_mul (mul_nonneg (hlam b) (by positivity))]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul hpr hp (hint b t) (by positivity)).trans_eq (by ring))
        · refine le_add_left ?_
          have ht : t ∈ T := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => hball _ (hA k),hs⟩
          simp only [ht,ite_true]
          rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hw _)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpr) (lapse_whole G hr hrq hq u b t)
      · push Not at hA
        obtain ⟨k,hk⟩ := hA
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _),zero_mul,ENNReal.ofReal_zero]
        exact zero_le
    refine (Finset.sum_le_sum fun t _ => hpt t).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
    · rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [Finset.sum_comm]
      simp only [sum_weight_coord a (fun x => ENNReal.ofReal (response G r u x)),Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have h₁ : ∑ x, a x * ENNReal.ofReal (response G r u x) ≤ ∑ x ∈ Ball, ENNReal.ofReal (response G r u x) := by
        simp only [a,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => hball x (Finset.mem_filter.mp hx).2) fun _ _ _ => zero_le
      have h₂ : ∑ x, a x ≤ ENNReal.ofReal n := by
        simp only [a,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [ENNReal.ofReal_natCast]
        exact_mod_cast hn
      have h₃ : ((m+2:ℕ):ℝ≥0∞) = ENNReal.ofReal ((m:ℝ)+2) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      rw [h₃]
      calc _ ≤ ENNReal.ofReal (ω^(m+2)*c) * (ENNReal.ofReal ((m:ℝ)+2) *
            ((∑ x ∈ Ball, ENNReal.ofReal (response G r u x)) * (ENNReal.ofReal n)^(m+1))) := by gcongr
        _ = _ := by
          have e : ENNReal.ofReal (bareCoef ν C ω m n l) = ENNReal.ofReal (ω^(m+2)*c) *
              (ENNReal.ofReal ((m:ℝ)+2) * (ENNReal.ofReal n)^(m+1)) := by
            rw [← ENNReal.ofReal_pow (Nat.cast_nonneg _),← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            rfl
          rw [e]
          ring
    · rw [Finset.sum_ite_mem,Finset.univ_inter,← lintegral_finsetSum _ fun t _ =>
        Finset.measurable_prod _ fun k _ =>
          (show Measurable fun h : History ↥Λ => q (t k) - h 0 (t k) by fun_prop).ennreal_ofReal]
      refine lintegral_mono_ae ?_
      filter_upwards [Marked.law_bound G u b hr] with h hh
      exact collide (hh.2.trans hrq) hq hl hD hic hblock b (m+1)
  refine (Finset.sum_le_sum fun b _ => show _ ≤ τ b * (ENNReal.ofReal (lam b) *
    (ENNReal.ofReal (bareCoef ν C ω m n l) * ∑ x ∈ Ball, ENNReal.ofReal (response G r u x)) +
      ENNReal.ofReal (ω^(m+2)) * ∫⁻ h, crossing q Ball o ic nc m (h 0) ∂Marked.law G r u b) from by
    by_cases hτb : τ b = 0
    · rw [hτb,zero_mul,zero_mul]
    · exact mul_le_mul' le_rfl (hb b hτb)).trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun b _ => by ring) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
