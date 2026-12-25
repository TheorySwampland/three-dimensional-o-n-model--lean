module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Signal
import MaximalCorrelation.Curvature

/-! Differences of the two-point function across an empty strip,
continuity/prediction.md (3). A step along a mirror normal is a transfer step,
and every lattice step is a difference of two such steps. The second difference
in a transverse direction is a combination of second differences along normals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.IsReading

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal exists_dist_eq_coord)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}
  {x : Site} {k : ℤ} {j b R : ℕ}

private theorem data (h : IsReading ν φ T) (n : Normal) (hx : k + b ≤ n.ht x)
    (hk : 2 * (j : ℤ) + b ≤ k) :
    Real.sqrt (n.pair ν.toMeasure k (fun σ => φ (σ x)) (fun σ => φ (σ x)) 0 *
      n.pair ν.toMeasure k (fun σ => φ (σ ((k - j) • n.v))) (fun σ => φ (σ ((k - j) • n.v))) 0) ≤
        T (axis b) ∧
    ∀ i : ℕ, n.pair ν.toMeasure k (fun σ => φ (σ x)) (fun σ => φ (σ ((k - j) • n.v))) (j + i) =
      T (x + i • n.v) := by
  have hd (y : Site) (hy : k + b ≤ n.ht y) :
      n.pair ν.toMeasure k (fun σ => φ (σ y)) (fun σ => φ (σ y)) 0 ≤ T (axis b) := by
    rw [h.pair_eq,Nat.cast_zero,sub_zero,Normal.mirror,sub_add_cancel_left,← neg_smul,neg_sub]
    exact h.smul_le n (by omega)
  have hy : n.ht ((k - j) • n.v) = 2 * (k - j) := n.ht_zsmul_v _
  constructor
  · rw [← Real.sqrt_mul_self (h.nonneg (axis b))]
    apply Real.sqrt_le_sqrt
    refine mul_le_mul (hd x hx) (hd _ (by rw [hy]; omega)) ?_ (h.nonneg _)
    rw [h.pair_eq]
    exact h.nonneg _
  · intro i
    rw [h.pair_eq,Normal.mirror,hy,← add_smul,
      show k - j + (k - ↑(j + i) - 2 * (k - j)) = -(i : ℤ) by omega,neg_smul,sub_neg_eq_add,
      natCast_zsmul]

private theorem sides (n : Normal) (hx : k + b ≤ n.ht x) (hk : 2 * (j : ℤ) + b ≤ k) :
    {x} ⊆ {z | k ≤ n.ht z} ∧ {(k - j) • n.v} ⊆ {z | k ≤ n.ht z} := by
  constructor <;> apply Set.singleton_subset_iff.mpr
  · change k ≤ n.ht x
    omega
  · change k ≤ n.ht ((k - j) • n.v)
    rw [n.ht_zsmul_v]
    omega

/-- One transfer step at height at least `2 * (j + b)`. -/
theorem step (h : IsReading ν φ T) (n : Normal) (hx : 2 * (j : ℤ) + 2 * b ≤ n.ht x) :
    |T (x + n.v) - T x| ≤ T (axis b) / (2 * (j : ℝ) + 1) := by
  have h1 : 2 * (j : ℤ) + b + b ≤ n.ht x := by omega
  obtain ⟨hs,he⟩ := h.data n h1 le_rfl
  obtain ⟨ha,hb⟩ := sides n h1 le_rfl
  have hd := n.pair_diff_le_sharp h.positive (Set.finite_singleton x) ha
    (Set.finite_singleton _) hb (h.site x) (h.site _) j
  have h0 := he 0
  rw [add_zero,zero_smul,add_zero] at h0
  rw [h0,he 1,one_smul,abs_sub_comm] at hd
  exact hd.trans (div_le_div_of_nonneg_right hs (by positivity))

/-- The second difference along a normal at height at least `2 * (j + b)`. -/
theorem second (h : IsReading ν φ T) (n : Normal) (hx : 2 * (j : ℤ) + 2 * b ≤ n.ht x) :
    |T x - 2 * T (x + n.v) + T (x + 2 • n.v)| ≤ T (axis b) / ((j : ℝ) + 1) ^ 2 := by
  have h1 : 2 * (j : ℤ) + b + b ≤ n.ht x := by omega
  obtain ⟨hs,he⟩ := h.data n h1 le_rfl
  obtain ⟨ha,hb⟩ := sides n h1 le_rfl
  have hd := n.pair_second_diff_le h.positive (Set.finite_singleton x) ha
    (Set.finite_singleton _) hb (h.site x) (h.site _) j
  have h0 := he 0
  rw [add_zero,zero_smul,add_zero] at h0
  rw [h0,he 1,he 2,one_smul] at hd
  exact hd.trans (div_le_div_of_nonneg_right hs (by positivity))

private theorem gradient_side (h : IsReading ν φ T) (hR : 16 ≤ R) {i : Fin 3}
    (hx : (R : ℤ) ≤ x i) (m : Fin 3) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    |T (x + Pi.single m s) - T x| ≤ 16 / R * T (axis (R / 4)) := by
  let B := T (axis (R / 4)) / (2 * ((R / 8 : ℕ) : ℝ) + 1)
  have hB (n : Normal) {z : Site} (hz : (R : ℤ) - 2 ≤ n.ht z) : |T (z + n.v) - T z| ≤ B :=
    h.step n (by omega)
  have hT := h.nonneg (axis (R / 4))
  have hc : 2 * B ≤ 16 / R * T (axis (R / 4)) := by
    have hr : (R : ℝ) ≤ 8 * (2 * ((R / 8 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show R ≤ 8 * (2 * (R / 8) + 1) by omega)
    have hp : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
    unfold B
    rw [mul_div_assoc',div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
    nlinarith only [mul_le_mul_of_nonneg_left hr hT]
  have hj (y z : Site) (hy : |T z - T y| ≤ B) (hz : |T z - T x| ≤ B) :
      |T y - T x| ≤ 16 / R * T (axis (R / 4)) := by
    rw [abs_sub_comm] at hy
    exact (abs_sub_le _ (T z) _).trans ((add_le_add hy hz).trans (by linarith only [hc]))
  have h0 : 0 ≤ B := by unfold B; positivity
  by_cases hm : i = m
  · subst m
    rcases hs with rfl | rfl
    · exact hj _ _ (by rw [Normal.axis_v,sub_self,abs_zero]; exact h0)
        (hB (Normal.axis i) (by rw [Normal.axis_ht]; omega))
    · refine hj _ x ?_ (by rw [sub_self,abs_zero]; exact h0)
      have hb := hB (Normal.axis i) (z := x + Pi.single i (-1))
        (by rw [Normal.axis_ht,Pi.add_apply,Pi.single_eq_same]; omega)
      rwa [Normal.axis_v,add_assoc,← Pi.single_add,neg_add_cancel,Pi.single_zero,add_zero] at hb
  · have hs' : -s = 1 ∨ -s = -1 := by omega
    let y := x + Pi.single m s
    have hyi : y i = x i := by simp [y,hm]
    have hym : y m = x m + s := by simp [y]
    rcases le_total 0 (s * x m) with hq | hq
    · let z := x + Pi.single i (-1)
      have hzi : z i = x i - 1 := by simp [z,sub_eq_add_neg]
      have hzm : z m = x m := by simp [z,Ne.symm hm]
      have h1 := hB (Normal.axis i) (z := z) (by rw [Normal.axis_ht,hzi]; omega)
      have h2 := hB (Normal.diag i m hm s hs) (z := z) (by rw [Normal.diag_ht,hzi,hzm]; omega)
      have e1 : z + (Normal.axis i).v = x := by
        rw [Normal.axis_v,add_assoc,← Pi.single_add,neg_add_cancel,Pi.single_zero,add_zero]
      have e2 : z + (Normal.diag i m hm s hs).v = y := by
        rw [Normal.diag_v,← add_assoc,← Normal.axis_v,e1]
      rw [e1,abs_sub_comm] at h1
      rw [e2,abs_sub_comm] at h2
      exact hj _ z h2 h1
    · have h1 := hB (Normal.axis i) (z := x) (by rw [Normal.axis_ht]; omega)
      have h2 := hB (Normal.diag i m hm (-s) hs') (z := y) (by
        rw [Normal.diag_ht,hyi,hym]
        have : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
        have he : -s * (x m + s) = -(s * x m) - s * s := by ring
        omega)
      have e2 : y + (Normal.diag i m hm (-s) hs').v = x + (Normal.axis i).v := by
        rw [Normal.diag_v,Normal.axis_v,Pi.single_neg]
        unfold y
        abel
      rw [e2] at h2
      exact hj _ _ h2 h1

/-- Nearest-neighbour differences at distance at least `R`. -/
theorem gradient (h : IsReading ν φ T) (hR : 16 ≤ R) (hx : (R : ℝ) ≤ ‖x‖) (m : Fin 3) :
    |T (x + Pi.single m 1) - T x| ≤ 16 / R * T (axis (R / 4)) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x 0
  simp only [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero] at hi
  rw [hi] at hx
  have ht : (R : ℤ) ≤ |x i| := by exact_mod_cast hx
  rcases le_total 0 (x i) with hs | hs
  · rw [abs_of_nonneg hs] at ht
    exact h.gradient_side hR ht m (.inl rfl)
  · rw [abs_of_nonpos hs] at ht
    have hg := h.gradient_side hR (x := -x) ht m (.inr rfl)
    rwa [Pi.single_neg,← neg_add,h.neg,h.neg] at hg

private theorem transverse_side (h : IsReading ν φ T) {i m : Fin 3} (hm : i ≠ m)
    (hx : 2 * (j : ℤ) + 2 * b + 2 + |x m| ≤ x i) :
    |T (x + Pi.single m 1) - 2 * T x + T (x - Pi.single m 1)| ≤
      2 * T (axis b) / ((j : ℝ) + 1) ^ 2 := by
  have ha := abs_le.mp (le_refl |x m|)
  let u : Site := Pi.single i 1
  let v : Site := Pi.single m 1
  have hu : u i = 1 ∧ u m = 0 := by simp [u,Ne.symm hm]
  have hv : v m = 1 ∧ v i = 0 := by simp [v,hm]
  have h1 := h.second (Normal.diag i m hm 1 (.inl rfl)) (x := x - u - v) (j := j) (b := b) (by
    simp only [Normal.diag_ht,Pi.sub_apply,hu,hv]; omega)
  have h2 := h.second (Normal.diag i m hm (-1) (.inr rfl)) (x := x - u + v) (j := j) (b := b) (by
    simp only [Normal.diag_ht,Pi.sub_apply,Pi.add_apply,hu,hv]; omega)
  have h3 := h.second (Normal.axis i) (x := x - u + v) (j := j) (b := b) (by
    simp only [Normal.axis_ht,Pi.sub_apply,Pi.add_apply,hu,hv]; omega)
  have h4 := h.second (Normal.axis i) (x := x - u - v) (j := j) (b := b) (by
    simp only [Normal.axis_ht,Pi.sub_apply,hu,hv]; omega)
  simp only [Normal.diag_v,Normal.axis_v,Pi.single_neg,two_smul] at h1 h2 h3 h4
  change |T _ - 2 * T (x - u - v + (u + v)) + T (x - u - v + (u + v + (u + v)))| ≤ _ at h1
  change |T _ - 2 * T (x - u + v + (u + -v)) + T (x - u + v + (u + -v + (u + -v)))| ≤ _ at h2
  change |T _ - 2 * T (x - u + v + u) + T (x - u + v + (u + u))| ≤ _ at h3
  change |T _ - 2 * T (x - u - v + u) + T (x - u - v + (u + u))| ≤ _ at h4
  change |T (x + v) - 2 * T x + T (x - v)| ≤ _
  rw [show x - u - v + (u + v) = x by abel,show x - u - v + (u + v + (u + v)) = x + u + v by abel] at h1
  rw [show x - u + v + (u + -v) = x by abel,
    show x - u + v + (u + -v + (u + -v)) = x + u - v by abel] at h2
  rw [show x - u + v + u = x + v by abel,show x - u + v + (u + u) = x + u + v by abel] at h3
  rw [show x - u - v + u = x - v by abel,show x - u - v + (u + u) = x + u - v by abel] at h4
  rw [mul_div_assoc]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

/-- Second differences in a direction transverse to a dominant coordinate. -/
theorem transverse (h : IsReading ν φ T) {i m : Fin 3} (hm : i ≠ m)
    (hx : 2 * (j : ℤ) + 2 * b + 2 + |x m| ≤ |x i|) :
    |T (x + Pi.single m 1) - 2 * T x + T (x - Pi.single m 1)| ≤
      2 * T (axis b) / ((j : ℝ) + 1) ^ 2 := by
  rcases le_total 0 (x i) with hs | hs
  · rw [abs_of_nonneg hs] at hx
    exact h.transverse_side hm hx
  · rw [abs_of_nonpos hs] at hx
    have hg := h.transverse_side hm (x := -x) (j := j) (b := b)
      (by rwa [Pi.neg_apply,abs_neg,Pi.neg_apply])
    rw [show -x + Pi.single m 1 = -(x - Pi.single m 1) by abel,
      show -x - Pi.single m 1 = -(x + Pi.single m 1) by abel,h.neg,h.neg,h.neg] at hg
    convert hg using 2
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.IsReading
end
