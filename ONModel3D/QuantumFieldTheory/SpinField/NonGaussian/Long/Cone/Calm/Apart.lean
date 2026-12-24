module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Cleave
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Collide
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Axis

/-! The tuples of marks on a chosen set of good sites, for one weak leg and one
terminal vertex. The separated tuples are paid by responses over a fixed ball and
both pads of every site, the others by one largest cell and free coordinates of the
whole path. Both bounds no longer depend on the chosen set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Arm Bridge.Chain Bridge.Chain.Adaptive Relative.Weak Relative
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}

/-- The responses which pay the separated tuples, over a fixed ball and both pads. -/
def owedBall (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C : ℝ) (r : ↥Λ → ℝ)
    (h0 : (0:Site) ∈ Λ) (Ball : Finset ↥Λ) (u : ↥Λ) (j : ℕ) (V R : ℝ) (m n : ℕ) : ℝ :=
  ((m:ℝ)+2) * (n:ℝ)^(m+1) * (4 * ∑ x ∈ Ball, response (freeGraph betaChi_pos.le Λ) r u x) +
    V⁻¹ * ((((m:ℝ)+2) * (n:ℝ)^(m+1) + ((m:ℝ)+2) * ((m:ℝ)+1) * (n:ℝ)^m) *
        ∑ x ∈ Ball, nearPrice ν ρ C r u j R x +
      ((m:ℝ)+2) * ((m:ℝ)+1) * (n:ℝ)^m * (64 * ∑ y ∈ Ball, ∑ x ∈ Ball,
        (pairResponse (freeGraph betaChi_pos.le Λ) r u (retract h0 (y.val + axisStep j)) x +
          pairResponse (freeGraph betaChi_pos.le Λ) r u (retract h0 (y.val - axisStep j)) x)))

theorem nearPrice_nonneg {C : ℝ} (hC : 0 ≤ C) {r : ↥Λ → ℝ} (hr : 0 ≤ r) (u : ↥Λ) (j : ℕ)
    {R : ℝ} (hR : 0 < R) (x : ↥Λ) (hν : IsFreeBoundaryState betaChi ν) (ρ' : ℝ) :
    0 ≤ nearPrice ν ρ' C r u j R x := by
  unfold nearPrice
  have := Threshold.axial_nonneg hν (2^j)
  have := (NearLeg.width_pos hν ρ' j).le
  have := (Threshold.boxDensity_pos hν (show 0 < 2^j by positivity)).le
  have h₁ : 0 ≤ ∑ z ∈ ring Λ j x, pairResponse (freeGraph betaChi_pos.le Λ) r u z x :=
    Finset.sum_nonneg fun z _ => pairResponse_nonneg _ hr _ _ _
  have h₂ := response_nonneg (freeGraph betaChi_pos.le Λ) r u x
  positivity

/-- The chosen set has at most n sites and lies in the ball. -/
theorem owed_le (hν : IsFreeBoundaryState betaChi ν) {ρ C : ℝ} (hC : 0 ≤ C) {r : ↥Λ → ℝ}
    (hr : 0 ≤ r) (h0 : (0:Site) ∈ Λ) {A Ball : Finset ↥Λ} (hA : A ⊆ Ball) {n : ℕ}
    (hn : A.card ≤ n) (u : ↥Λ) (j : ℕ) {V R : ℝ} (hV : 0 < V) (hR : 0 < R) (m : ℕ) :
    owedBound ν ρ C r h0 A u (axisPad ν r h0 j) j V R m ≤ owedBall ν ρ C r h0 Ball u j V R m n := by
  set G := freeGraph betaChi_pos.le Λ
  have hc : ((A.card:ℕ):ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have hp1 : (A.card:ℝ)^(m+1) ≤ (n:ℝ)^(m+1) := pow_le_pow_left₀ hc0 hc _
  have hp0 : (A.card:ℝ)^m ≤ (n:ℝ)^m := pow_le_pow_left₀ hc0 hc _
  have hVi : 0 ≤ V⁻¹ := (inv_pos.mpr hV).le
  have hresp : ∑ x ∈ A, response G r u x ≤ ∑ x ∈ Ball, response G r u x :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => response_nonneg ..
  have hnear : ∑ x ∈ A, nearPrice ν ρ C r u j R x ≤ ∑ x ∈ Ball, nearPrice ν ρ C r u j R x :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => nearPrice_nonneg hC hr u j hR x hν ρ
  have hpad (y x : ↥Λ) : pairResponse G r u (retract h0 (axisPad ν r h0 j y.val)) x ≤
      pairResponse G r u (retract h0 (y.val + axisStep j)) x +
        pairResponse G r u (retract h0 (y.val - axisStep j)) x := by
    unfold axisPad
    split_ifs
    · exact le_add_of_nonneg_right (pairResponse_nonneg _ hr _ _ _)
    · exact le_add_of_nonneg_left (pairResponse_nonneg _ hr _ _ _)
  have hoff : ∑ x ∈ A, ∑ y ∈ A, pairResponse G r u (retract h0 (axisPad ν r h0 j y.val)) x ≤
      ∑ y ∈ Ball, ∑ x ∈ Ball, (pairResponse G r u (retract h0 (y.val + axisStep j)) x +
        pairResponse G r u (retract h0 (y.val - axisStep j)) x) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hpad y x).trans ?_
    have hnn (y x : ↥Λ) : 0 ≤ pairResponse G r u (retract h0 (y.val + axisStep j)) x +
        pairResponse G r u (retract h0 (y.val - axisStep j)) x :=
      add_nonneg (pairResponse_nonneg _ hr _ _ _) (pairResponse_nonneg _ hr _ _ _)
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hA
      fun x _ _ => hnn y x).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hA fun y _ _ =>
      Finset.sum_nonneg fun x _ => hnn y x
  have hS1 : 0 ≤ ∑ x ∈ A, response G r u x := Finset.sum_nonneg fun x _ => response_nonneg ..
  have hS2 : 0 ≤ ∑ x ∈ A, nearPrice ν ρ C r u j R x :=
    Finset.sum_nonneg fun x _ => nearPrice_nonneg hC hr u j hR x hν ρ
  have hS3 : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, pairResponse G r u (retract h0 (axisPad ν r h0 j y.val)) x :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => pairResponse_nonneg _ hr _ _ _
  unfold owedBound owedBall
  gcongr

theorem padUnit_pos (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (j : ℕ) {C : ℝ} (hC : 0 < C) :
    0 < padUnit ν ρ j C :=
  div_pos (mul_pos (mul_pos hC (Threshold.boxDensity_pos hν (by positivity))) (NearLeg.width_pos hν ρ j))
    (Threshold.axial_pos hν _)

theorem tupleCost_nonneg (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (k ℓ j : ℕ) {C : ℝ}
    (hC : 0 < C) : 0 ≤ tupleCost ν ρ k ℓ j C := by
  have := Threshold.axial_nonneg hν ℓ
  have := Threshold.axial_nonneg hν (2^j)
  have := (NearLeg.width_pos hν ρ j).le
  have := (padUnit_pos hν ρ j hC).le
  have : 0 ≤ Threshold.boxDensity ν ℓ := by
    unfold Threshold.boxDensity
    exact div_nonneg (Threshold.boxSum_pos hν ℓ).le (by positivity)
  have : 0 ≤ 72 * Qualification.amplitude ν (ℓ/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  unfold tupleCost
  positivity

open scoped Classical in
/-- The tuples of marks on a chosen set of good sites with at most n sites. -/
theorem apart (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {D : ℕ} {C : ℝ}, 0 < D → 0 < C → ∀ {Λ : Finset Site} {q r : ↥Λ → ℝ}
      (h0 : (0:Site) ∈ Λ) {Pool P : Set ↥Λ} {Ball : Finset ↥Λ} {u : ↥Λ} {τ : ↥Λ → ℝ≥0∞}
      {φ lam : ↥Λ → ℝ} {ω R : ℝ} {ℓ j n ic nc : ℕ} {o : Site}, 0 ≤ lam →
      (∀ b, τ b ≠ 0 → Priced ν ρ (m+2) D C h0 q Pool b ℓ j (lam b)) → (∀ x ∈ P, x ∈ Pool) →
      0 ≤ r → r ≤ q → q ≤ 1 → 0 < ℓ → 0 < R → 0 ≤ φ → 0 ≤ ω → (∀ x, φ x ≤ ω) →
      GoodPads ν r h0 (Finset.univ.filter (· ∈ P)) (axisPad ν r h0 j) j →
      (∀ x ∈ P, R ≤ around (freeGraph betaChi_pos.le Λ) (ring Λ j) r x) → (∀ x ∈ P, x ∈ Ball) →
      (Finset.univ.filter (· ∈ P)).card ≤ n → D*ℓ + 2*ℓ ≤ 2^ic →
      (∀ y ∈ Ball, y.val ∈ block o (ic+nc)) →
      ∑ b, τ b * ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, P.indicator φ (t k)) *
          ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law (freeGraph betaChi_pos.le Λ) r u b) ≤
        (∑ b, τ b * ENNReal.ofReal (lam b)) * ENNReal.ofReal (ω^(m+2) * (4^(m+2) / axial ν (2^j) *
            tupleCost ν ρ (m+2) ℓ j C) * owedBall ν ρ C' r h0 Ball u j (padUnit ν ρ j C) R m n) +
          ENNReal.ofReal (ω^(m+2)) * ∑ b, τ b * ∫⁻ h, (((((m+1:ℕ):ℝ≥0∞)+1)^2 +
            (((m+1:ℕ):ℝ≥0∞)+1)) * (27 * cellMax o ic nc (h 0)) *
              (∑ x ∈ Ball, ENNReal.ofReal (q x - h 0 x))^(m+1))
                ∂Marked.law (freeGraph betaChi_pos.le Λ) r u b := by
  obtain ⟨C',hC',hcl⟩ := cleave hν hρ hρ' m
  refine ⟨C',hC',?_⟩
  intro D C hD hC Λ q r h0 Pool P Ball u τ φ lam ω R ℓ j n ic nc o hlam hT hPool hr0 hrq hq1 hℓ0 hR hφ hω hφω hpads hring hball
    hn hic hblock
  set G := freeGraph betaChi_pos.le Λ
  set A := Finset.univ.filter (· ∈ P)
  have hAB : A ⊆ Ball := fun x hx => hball x (Finset.mem_filter.mp hx).2
  have hw : 0 ≤ P.indicator φ := fun y => Set.indicator_nonneg (fun y _ => hφ y) y
  have hwA : ∀ x ∈ A, P.indicator φ x ≤ ω := fun x _ => by
    by_cases hx : x ∈ P
    · rw [Set.indicator_of_mem hx]; exact hφω x
    · rw [Set.indicator_of_notMem hx]; exact hω
  have hw0 : ∀ x, x ∉ A → P.indicator φ x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) _
  have hκ : 0 ≤ ω^(m+2) * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C) :=
    mul_nonneg (pow_nonneg hω _) (mul_nonneg (div_nonneg (by positivity)
      (Threshold.axial_nonneg hν _)) (tupleCost_nonneg hν ρ _ _ _ hC))
  have hb (b : ↥Λ) (hτb : τ b ≠ 0) : ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, P.indicator φ (t k)) *
      ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤
      ENNReal.ofReal (lam b) * ENNReal.ofReal (ω^(m+2) * (4^(m+2) / axial ν (2^j) *
        tupleCost ν ρ (m+2) ℓ j C) * owedBall ν ρ C' r h0 Ball u j (padUnit ν ρ j C) R m n) +
      ENNReal.ofReal (ω^(m+2)) * ∫⁻ h, (((((m+1:ℕ):ℝ≥0∞)+1)^2 + (((m+1:ℕ):ℝ≥0∞)+1)) *
        (27 * cellMax o ic nc (h 0)) * (∑ x ∈ Ball, ENNReal.ofReal (q x - h 0 x))^(m+1))
          ∂Marked.law G r u b := by
    refine (hcl hC h0 (A := A) (P := Ball) (b := b) (u := u) (f := axisPad ν r h0 j) (ℓ := ℓ) (i := j)
      (hlam b) (hT b hτb) (fun x hx => hPool x (Finset.mem_filter.mp hx).2) hr0 hrq hq1 hpads hR (fun x hx => hring x (Finset.mem_filter.mp hx).2) hAB hw hω hwA
      hw0).trans (add_le_add ?_ ?_)
    · rw [← ENNReal.ofReal_mul (hlam b)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (owed_le (ρ := ρ) hν hC'.le hr0 h0 hAB hn u j
        (padUnit_pos hν ρ j hC) hR m) hκ) (hlam b)
      exact (le_of_eq (by ring)).trans this
    · refine mul_le_mul' le_rfl ?_
      rw [← lintegral_finsetSum _ fun t _ => Finset.measurable_prod _ fun k _ =>
        (show Measurable fun h : History ↥Λ => q (t k) - h 0 (t k) by fun_prop).ennreal_ofReal]
      refine lintegral_mono_ae ?_
      filter_upwards [Marked.law_bound G u b hr0] with h hh
      exact collide (hh.2.trans hrq) hq1 hℓ0 hD hic hblock b (m+1)
  refine (Finset.sum_le_sum fun b _ => show _ ≤ τ b * (ENNReal.ofReal (lam b) *
    ENNReal.ofReal (ω^(m+2) * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C) *
      owedBall ν ρ C' r h0 Ball u j (padUnit ν ρ j C) R m n) + ENNReal.ofReal (ω^(m+2)) * _) from by
    by_cases hτb : τ b = 0
    · rw [hτb,zero_mul,zero_mul]
    · exact mul_le_mul' le_rfl (hb b hτb)).trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun b _ => by ring) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
