module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Weight
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Difference identities, convolution and the Cauchy inequality for
two-sided geometric averages, arrival/radial.md, section 递减列. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

variable {ρ C : ℝ} {f g : ℕ → ℝ}

theorem average_add (h0 : 0 ≤ ρ) (h1 : ρ < 1) {C' : ℝ} (hf : ∀ i, |f i| ≤ C)
    (hg : ∀ i, |g i| ≤ C') (j : ℕ) :
    average ρ (fun i => f i + g i) j = average ρ f j + average ρ g j := by
  simp only [average, mul_add]
  exact (summable_average h0 h1 hf j).tsum_add (summable_average h0 h1 hg j)

theorem average_mul (c : ℝ) (j : ℕ) :
    average ρ (fun i => c * f i) j = c * average ρ f j := by
  simp only [average, mul_left_comm _ c, tsum_mul_left]

/-- Advancing the centre shifts the sequence and adds the first term. -/
theorem average_step (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, |f i| ≤ C) (j : ℕ) :
    average ρ f (j+1) = ρ^(j+1) * f 0 + average ρ (fun i => f (i+1)) j := by
  rw [average, (summable_average h0 h1 hf (j+1)).tsum_eq_zero_add]
  congr 1
  · simp [Nat.dist]
  · refine tsum_congr fun i => ?_
    rw [Nat.dist_succ_succ]

/-- The weights are the Green kernel of a second difference. -/
theorem average_second (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, |f i| ≤ C) (j : ℕ) :
    (1+ρ^2) * average ρ f (j+1) - ρ * (average ρ f j + average ρ f (j+2)) =
      (1-ρ^2) * f (j+1) := by
  have h (k : ℕ) := summable_average h0 h1 hf k
  rw [average, average, average, ← (h j).tsum_add (h (j+2)), ← tsum_mul_left, ← tsum_mul_left,
    ← ((h (j+1)).mul_left _).tsum_sub (((h j).add (h (j+2))).mul_left _),
    tsum_eq_single (j+1)]
  · have e1 : Nat.dist (j+1) (j+1) = 0 := by simp [Nat.dist]
    have e2 : Nat.dist (j+1) j = 1 := by simp [Nat.dist]
    have e3 : Nat.dist (j+1) (j+2) = 1 := by simp only [Nat.dist]; omega
    rw [e1, e2, e3]
    ring
  · intro i hi
    rcases Nat.lt_or_ge i (j+1) with hl | hl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hl)
      have e1 : Nat.dist i (i+m+1) = m+1 := by simp only [Nat.dist]; omega
      have e2 : Nat.dist i (i+m) = m := by simp only [Nat.dist]; omega
      have e3 : Nat.dist i (i+m+2) = m+2 := by simp only [Nat.dist]; omega
      rw [e1, e2, e3]
      ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show j+2 ≤ i by omega)
      have e1 : Nat.dist (j+2+m) (j+1) = m+1 := by simp only [Nat.dist]; omega
      have e2 : Nat.dist (j+2+m) j = m+2 := by simp only [Nat.dist]; omega
      have e3 : Nat.dist (j+2+m) (j+2) = m := by simp only [Nat.dist]; omega
      rw [e1, e2, e3]
      ring

theorem near_sum (h0 : 0 ≤ ρ) (h1 : ρ < 1) (j : ℕ) :
    ∑' i, ρ ^ Nat.dist i j = (1 + ρ - ρ^(j+1)) / (1-ρ) := by
  have hp : 1 - ρ ≠ 0 := by linarith
  induction j with
  | zero =>
    simp only [Nat.dist_zero_right, tsum_geometric_of_lt_one h0 h1, zero_add, pow_one,
      add_sub_cancel_right, one_div]
  | succ j ih =>
    have h := average_step (f := fun _ => 1) (C := 1) h0 h1 (fun _ => by simp) j
    simp only [average, mul_one] at h
    rw [h, ih]
    field_simp
    ring

theorem near_sum_le (h0 : 0 ≤ ρ) (h1 : ρ < 1) (j : ℕ) :
    ∑' i, ρ ^ Nat.dist i j ≤ 2 / (1-ρ) := by
  rw [near_sum h0 h1]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 (j+1)]) (by linarith)

theorem average_le (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, |f i| ≤ C) (j : ℕ) :
    |average ρ f j| ≤ 2 / (1-ρ) * C :=
  (average_bound h0 h1 hf j).trans (mul_le_mul_of_nonneg_right (near_sum_le h0 h1 j)
    ((abs_nonneg _).trans (hf 0)))

theorem average_ratio {σ : ℝ} (hσ : 0 ≤ σ) (hs : σ ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, 0 ≤ f i)
    (hC : ∀ i, |f i| ≤ C) (j : ℕ) : average σ f j ≤ average ρ f j :=
  (summable_average hσ (hs.trans_lt h1) hC j).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ hs _) (hf i))
    (summable_average (hσ.trans hs) h1 hC j)

/-- A delay by `l` steps costs a fixed factor. -/
theorem average_delay (h0 : 0 < ρ) (h1 : ρ < 1) (hf : ∀ i, 0 ≤ f i) (hC : ∀ i, |f i| ≤ C)
    (l j : ℕ) : average ρ (fun i => f (i-l)) j ≤ (1+ρ⁻¹)^l * average ρ f j := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hb : ∀ i, |f (i-(l+1))| ≤ C := fun i => hC _
    have hs := summable_average h0.le h1 hb j
    have hg : ∀ i, 0 ≤ f (i-l) := fun i => hf _
    have hl : average ρ (fun i => f (i-(l+1))) j ≤
        average ρ (fun i => f (i-l)) j + ρ⁻¹ * average ρ (fun i => f (i-l)) j := by
      rw [average, hs.tsum_eq_zero_add]
      refine add_le_add ?_ ?_
      · simpa using le_average h0.le h1 hg (fun i => hC _) 0 j
      · rw [average, ← tsum_mul_left]
        refine ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum (fun i => ?_)
          ((summable_average h0.le h1 (fun i => hC (i-l)) j).mul_left _)
        rw [Nat.add_sub_add_right, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hg i)
        rw [← div_eq_inv_mul, le_div_iff₀ h0, ← pow_succ]
        refine pow_le_pow_of_le_one h0.le h1.le ?_
        simp only [Nat.dist]
        omega
    calc _ ≤ (1+ρ⁻¹) * average ρ (fun i => f (i-l)) j := by linarith
      _ ≤ (1+ρ⁻¹) * ((1+ρ⁻¹)^l * average ρ f j) := by gcongr
      _ = _ := by ring

/-- A narrower average is absorbed by a wider one. -/
theorem average_average {σ : ℝ} (hσ : 0 < σ) (hs : σ < ρ) (h1 : ρ < 1) (hf : ∀ i, 0 ≤ f i)
    (hC : ∀ i, |f i| ≤ C) (j : ℕ) :
    average ρ (average σ f) j ≤ 2 / (1-σ/ρ) * average ρ f j := by
  have h0 := hσ.trans hs
  have hσ1 := hs.trans h1
  have hr : σ/ρ < 1 := (div_lt_one h0).mpr hs
  let u : ℕ × ℕ → ℝ := fun p => ρ ^ Nat.dist p.1 j * (σ ^ Nat.dist p.2 p.1 * f p.2)
  have hu : Summable u := by
    refine (summable_prod_of_nonneg fun p => ?_).mpr ⟨fun i => ?_, ?_⟩
    · exact mul_nonneg (pow_nonneg h0.le _) (mul_nonneg (pow_nonneg hσ.le _) (hf _))
    · exact (summable_average hσ.le hσ1 hC i).mul_left (ρ ^ Nat.dist i j)
    · simp only [u, tsum_mul_left]
      exact summable_average h0.le h1 (average_le hσ.le hσ1 hC) j
  have he : average ρ (average σ f) j = ∑' k, ∑' i, u (i,k) := by
    rw [hu.tsum_comm]
    simp only [average, u, tsum_mul_left]
  have hw (k : ℕ) : ∑' i, u (i,k) ≤ 2 / (1-σ/ρ) * (ρ ^ Nat.dist k j * f k) := by
    calc _ ≤ ∑' i, (σ/ρ) ^ Nat.dist i k * (ρ ^ Nat.dist k j * f k) := by
          refine (hu.prod_symm.prod_factor k).tsum_le_tsum (fun i => ?_)
            ((summable_near (by positivity) hr k).mul_right _)
          simp only [u]
          rw [← mul_assoc, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hf k)
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos h0 _), Nat.dist_comm k i,
            mul_right_comm, ← pow_add, mul_comm (σ ^ _)]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1.le ?_)
            (pow_nonneg hσ.le _)
          simp only [Nat.dist]
          omega
      _ ≤ _ := by
          rw [tsum_mul_right]
          exact mul_le_mul_of_nonneg_right (near_sum_le (by positivity) hr k)
            (mul_nonneg (pow_nonneg h0.le _) (hf k))
  rw [he]
  refine (hu.prod_symm.prod.tsum_le_tsum hw
    ((summable_average h0.le h1 hC j).mul_left _)).trans_eq ?_
  rw [tsum_mul_left, average]

/-- Cauchy for the averages of two nonnegative bounded sequences. -/
theorem average_sqrt (h0 : 0 ≤ ρ) (h1 : ρ < 1) {C' : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hC : ∀ i, |f i| ≤ C) (hC' : ∀ i, |g i| ≤ C') (j : ℕ) :
    average ρ (fun i => Real.sqrt (f i * g i)) j ≤
      Real.sqrt (average ρ f j * average ρ g j) := by
  have hF := summable_average h0 h1 hC j
  have hG := summable_average h0 h1 hC' j
  have hF0 := fun i => mul_nonneg (pow_nonneg h0 (Nat.dist i j)) (hf i)
  have hG0 := fun i => mul_nonneg (pow_nonneg h0 (Nat.dist i j)) (hg i)
  have ht (i : ℕ) : ρ ^ Nat.dist i j * Real.sqrt (f i * g i) =
      Real.sqrt (ρ ^ Nat.dist i j * f i) * Real.sqrt (ρ ^ Nat.dist i j * g i) := by
    rw [← Real.sqrt_mul (hF0 i), show ρ ^ Nat.dist i j * f i * (ρ ^ Nat.dist i j * g i) =
      (ρ ^ Nat.dist i j)^2 * (f i * g i) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg h0 _)]
  refine Real.tsum_le_of_sum_le (fun i => by positivity) fun s => ?_
  simp only [ht]
  refine (Real.sum_sqrt_mul_sqrt_le s hF0 hG0).trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => hF0 i)]
  refine Real.sqrt_le_sqrt (mul_le_mul (hF.sum_le_tsum s fun i _ => hF0 i)
    (hG.sum_le_tsum s fun i _ => hG0 i) (Finset.sum_nonneg fun i _ => hG0 i)
    (average_nonneg h0 hf j))

/-- The transferred cost and its average are bounded by the geometric mean. -/
theorem transfer_bound {a e : ℕ → ℝ} (hρ : 1/2 < ρ) (hρ1 : ρ < 1) (ha : ∀ i, 0 ≤ a i) (he : ∀ i, 0 ≤ e i)
    {C : ℝ} (haC : ∀ i, |a i| ≤ C) (heC : ∀ i, |e i| ≤ C) (l : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ j, 0 ≤ transfer l a e j ∧ transfer l a e j ≤ B ∧
      transfer l a e j ^ 2 ≤ B * (average ρ a j * average ρ e j) ∧
      average ρ (transfer l a e) j ^ 2 ≤ B * (average ρ a j * average ρ e j) := by
  have h0 : 0 < ρ := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (haC 0)
  let g : ℕ → ℝ := fun h => Real.sqrt (a (h-l) * e h)
  have hg0 (i) : 0 ≤ g i := Real.sqrt_nonneg _
  have hg (i) : |g i| ≤ C := by
    rw [abs_of_nonneg (hg0 i), Real.sqrt_le_left hC, sq]
    exact mul_le_mul ((le_abs_self _).trans (haC _)) ((le_abs_self _).trans (heC _)) (he _) hC
  let D := (1+ρ⁻¹)^l
  have hD : 0 ≤ D := by positivity
  let K := 2 / (1-(1/2)/ρ)
  have hK : 0 ≤ K := by
    have : (1/2)/ρ < 1 := (div_lt_one h0).mpr hρ
    exact div_nonneg zero_le_two (by linarith)
  have hs (j) : average ρ g j ^ 2 ≤ D * (average ρ a j * average ρ e j) := by
    have hA := average_nonneg h0.le (fun i => ha (i-l)) j
    have hE := average_nonneg h0.le he j
    calc _ ≤ Real.sqrt (average ρ (fun i => a (i-l)) j * average ρ e j) ^ 2 :=
          pow_le_pow_left₀ (average_nonneg h0.le hg0 j)
            (average_sqrt h0.le hρ1 (fun i => ha (i-l)) he (fun i => haC _) heC j) 2
      _ = average ρ (fun i => a (i-l)) j * average ρ e j := Real.sq_sqrt (mul_nonneg hA hE)
      _ ≤ D * average ρ a j * average ρ e j :=
          mul_le_mul_of_nonneg_right (average_delay h0 hρ1 ha haC l j) hE
      _ = _ := mul_assoc _ _ _
  have ht0 (j) : 0 ≤ transfer l a e j := average_nonneg (by norm_num) hg0 j
  have hp (j) : 0 ≤ average ρ a j * average ρ e j :=
    mul_nonneg (average_nonneg h0.le ha j) (average_nonneg h0.le he j)
  refine ⟨4*C + D + K^2*D, by positivity, fun j => ⟨ht0 j, ?_, ?_, ?_⟩⟩
  · have h := (le_abs_self _).trans (average_le (ρ := 1/2) (by norm_num) (by norm_num) hg j)
    have : transfer l a e j ≤ 4*C := h.trans_eq (by norm_num)
    nlinarith [mul_nonneg (sq_nonneg K) hD]
  · have h : transfer l a e j ≤ average ρ g j :=
      average_ratio (by norm_num) hρ.le hρ1 hg0 hg j
    have h2 := (pow_le_pow_left₀ (ht0 j) h 2).trans (hs j)
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (hp j))
    nlinarith [mul_nonneg (sq_nonneg K) hD]
  · have h : average ρ (transfer l a e) j ≤ K * average ρ g j :=
      average_average (by norm_num) hρ hρ1 hg0 hg j
    have h2 := pow_le_pow_left₀ (average_nonneg h0.le ht0 j) h 2
    rw [mul_pow] at h2
    refine (h2.trans (mul_le_mul_of_nonneg_left (hs j) (sq_nonneg K))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hp j)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
