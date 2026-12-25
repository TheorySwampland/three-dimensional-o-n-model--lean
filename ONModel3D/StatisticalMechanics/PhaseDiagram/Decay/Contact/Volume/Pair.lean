module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Amplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Row

/-! The second moment of the reading summed over all pairs of sites,
summable/contact.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open Growth (labels)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j k : Fin N}
  {M R : ℕ} {B : Finset Site} {f : Site → ℝ} {C K : ℝ}

/-- One pair of sites, at the best amplitudes. -/
theorem exists_pair (hC : 1 ≤ C) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hb : Bounds C ν.toMeasure i j k (box (M * R))) (hf : ∀ x, 0 ≤ f x)
    (he : Estimates K ν i j M R f B) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {x y : Site}
    (hx : x ∈ box (M * R)) (hy : y ∈ box (M * R)) :
    ∃ a : Fin 4 → ℝ, (∀ r, 0 < a r) ∧
      spread ν.toMeasure i j k (box (M * R)) f t (fun r _ _ => a r) x y ≤
      2048 * C ^ 4 * (K / R) * (kernel ν.toMeasure i j x y ^ 3 +
        t ^ 2 * (K / R) * kernel ν.toMeasure i j x y ^ 2 +
        (t ^ 2 * (K / R)) ^ 2 * kernel ν.toMeasure i j x y +
        (t ^ 2 * (K / R)) ^ 2 * lateral ν.toMeasure i j (box (M * R)) f t x y) + ε := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hU : 0 < K / R := div_pos (zero_lt_one.trans_le hK) hR0
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have rx := hb.reach_nonneg f hf x
  have ry := hb.reach_nonneg f hf y
  have qx := he.reach_sq x hx
  have qy := he.reach_sq y hy
  set u := reach ν.toMeasure i j (box (M * R)) f x
  set v := reach ν.toMeasure i j (box (M * R)) f y
  have huv : u * v ≤ K / R := by nlinarith [sq_nonneg (u - v)]
  have huv' : (u + v) ^ 2 ≤ 4 * (K / R) := by nlinarith [sq_nonneg (u - v)]
  have hκ₀ := hb.lateral_nonneg f hf 0 le_rfl x y
  have hκ := hb.lateral_nonneg f hf t ht.le x y
  have hF (s : ℝ) (hs : 0 ≤ s) (a : ℝ) (ha : 0 < a) :
      core ν.toMeasure i j k (box (M * R)) f 4 a s x y ≤
        C * (lateral ν.toMeasure i j (box (M * R)) f s x y + a ^ 2 * (4 * (K / R))) ^ 4 :=
    (hb.core_lateral f hf a s ha hs x y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (hb.lateral_nonneg f hf s hs x y) (by positivity))
        (add_le_add_right (mul_le_mul_of_nonneg_left huv' (sq_nonneg a)) _) 4) hC0)
  exact exists_spread (t := t) hC hU hε hκ₀ hκ (hb.kernel_nonneg x y)
    ((hb.lateral_le f hf 0 le_rfl x y).trans_eq (by ring))
    ((hb.lateral_le f hf t ht.le x y).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left huv (sq_nonneg t)) _) hC0))
    (hF 0 le_rfl) (hF t ht.le)

/-- All pairs, with an arbitrarily small error. -/
theorem exists_total (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hR : 1 ≤ R) (hb : Bounds C ν.toMeasure i j k (box (M * R))) (hf : ∀ x, 0 ≤ f x)
    (hB : B ⊆ box (M * R)) (he : Estimates K ν i j M R f B) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ a : Fin 4 → Site → Site → ℝ, (∀ r x y, 0 < a r x y) ∧
      ∑ x ∈ B, ∑ y ∈ B, spread ν.toMeasure i j k (box (M * R)) f t a x y ≤
      2048 * C ^ 4 * K ^ 2 * R ^ 2 * (K * (1 + Real.log R) + t ^ 2 * K ^ 2 +
        2 * (t ^ 4 * K ^ 3)) + ε := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set η := ε / ((B.card : ℝ) ^ 2 + 1) with hη
  have hη0 : 0 < η := by positivity
  have hc (x y : Site) : ∃ a : Fin 4 → ℝ, (∀ r, 0 < a r) ∧ (x ∈ box (M * R) → y ∈ box (M * R) →
      spread ν.toMeasure i j k (box (M * R)) f t (fun r _ _ => a r) x y ≤
      2048 * C ^ 4 * (K / R) * (kernel ν.toMeasure i j x y ^ 3 +
        t ^ 2 * (K / R) * kernel ν.toMeasure i j x y ^ 2 +
        (t ^ 2 * (K / R)) ^ 2 * kernel ν.toMeasure i j x y +
        (t ^ 2 * (K / R)) ^ 2 * lateral ν.toMeasure i j (box (M * R)) f t x y) + η) := by
    by_cases hxy : x ∈ box (M * R) ∧ y ∈ box (M * R)
    · obtain ⟨a, ha, h⟩ := exists_pair hC hK hR hb hf he ht hη0 hxy.1 hxy.2
      exact ⟨a, ha, fun _ _ => h⟩
    · exact ⟨fun _ => 1, fun _ => zero_lt_one, fun hx hy => absurd ⟨hx, hy⟩ hxy⟩
  choose a ha hs using hc
  refine ⟨fun r x y => a x y r, fun r x y => ha x y r, ?_⟩
  have hrow (x : Site) (hx : x ∈ B) :
      ∑ y ∈ B, spread ν.toMeasure i j k (box (M * R)) f t (fun r x y => a x y r) x y ≤
      2048 * C ^ 4 * (K / R) * (K * (1 + Real.log R) + t ^ 2 * K ^ 2 +
        2 * (t ^ 4 * K ^ 3)) + B.card * η := by
    refine (Finset.sum_le_sum fun y hy => hs x y (hB hx) (hB hy)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have e1 := he.kernel_cube x hx
    have e2 := mul_le_mul_of_nonneg_left (he.kernel_sq x hx)
      (show 0 ≤ t ^ 2 * (K / R) by positivity)
    have e3 := mul_le_mul_of_nonneg_left (he.kernel x hx)
      (show 0 ≤ (t ^ 2 * (K / R)) ^ 2 by positivity)
    have e4 := mul_le_mul_of_nonneg_left (he.lateral t ht.le x hx)
      (show 0 ≤ (t ^ 2 * (K / R)) ^ 2 by positivity)
    have r1 : t ^ 2 * (K / R) * (K * R) = t ^ 2 * K ^ 2 := by field_simp
    have r2 : (t ^ 2 * (K / R)) ^ 2 * (K * R ^ 2) = t ^ 4 * K ^ 3 := by field_simp
    rw [r1] at e2
    rw [r2] at e3 e4
    linarith
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_add]
  have hT : 0 ≤ K * (1 + Real.log R) + t ^ 2 * K ^ 2 + 2 * (t ^ 4 * K ^ 3) := by
    have : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
    positivity
  refine add_le_add ?_ ?_
  · calc _ ≤ K * R ^ 3 * (2048 * C ^ 4 * (K / R) * (K * (1 + Real.log R) + t ^ 2 * K ^ 2 +
          2 * (t ^ 4 * K ^ 3))) := mul_le_mul_of_nonneg_right he.card (by positivity)
      _ = _ := by field_simp
  · rw [hη, ← mul_assoc, ← sq, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- Positivity of a charged moment with several conjugate windows. -/
theorem corr_labels_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (S : Finset Site)
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) : ∀ P Q : Multiset Site,
    0 ≤ corr ν.toMeasure fun σ => labels i j P Q σ * conj (wave i j S f σ) ^ n := by
  induction n with
  | zero => intro P Q; simpa [corr, Growth.table] using Growth.Chain.table_nonneg hij h P Q
  | succ n ih =>
    intro P Q
    have hc := Growth.Chain.continuous_labels (N := N) i j
    have he (σ : SpinConfiguration N) : labels i j P Q σ * conj (wave i j S f σ) ^ (n + 1) =
        ∑ y ∈ S, (f y : ℂ) * (labels i j P (y ::ₘ Q) σ * conj (wave i j S f σ) ^ n) := by
      rw [pow_succ', ← mul_assoc,
        show conj (wave i j S f σ) = ∑ y ∈ S, (f y : ℂ) * conj (coord i j (σ y)) by
          simp [wave, map_sum], Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [labels, Multiset.map_cons, Multiset.prod_cons]
      ring
    simp only [he]
    rw [corr_sum S f (F := fun y σ => labels i j P (y ::ₘ Q) σ * conj (wave i j S f σ) ^ n)
      fun y => (hc P (y ::ₘ Q)).mul (by fun_prop)]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (ih P (y ::ₘ Q))

theorem touch_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (S : Finset Site)
    (hf : ∀ x, 0 ≤ f x) (B : Finset Site) : 0 ≤ touch ν.toMeasure i j S f B := by
  refine Finset.sum_nonneg fun x _ => div_nonneg ?_ (by norm_num)
  have hx := corr_labels_nonneg h hij S hf 4 (.replicate 4 x) 0
  simp only [labels, Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_zero,
    Multiset.prod_zero, mul_one] at hx
  exact hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
