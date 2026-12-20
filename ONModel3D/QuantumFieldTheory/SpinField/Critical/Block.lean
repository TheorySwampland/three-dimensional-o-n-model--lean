module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Susceptibility
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Second moments of finite spin sums. The estimate uses the full vector
spin and only requires stationarity and nonnegative dot correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint tileIndex)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Quadratic form associated to the translation-invariant dot correlation. -/
def spinForm (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site) (c : Site → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, c x * c y * spinTwoPoint ν (y - x)

def weightedSpin (S : Finset Site) (c : Site → ℝ) (σ : SpinConfiguration N) : SpinSpace N :=
  ∑ x ∈ S, c x • (σ x).val

theorem continuous_weightedSpin (S : Finset Site) (c : Site → ℝ) :
    Continuous (weightedSpin (N := N) S c) :=
  continuous_finsetSum S fun x _ => (continuous_const_smul (c x)).comp (continuous_spin N x)

theorem lpNorm_weightedSpin_sq (ht : IsTranslationInvariant ν) (S : Finset Site)
    (c : Site → ℝ) : lpNorm (weightedSpin S c) 2 ν.toMeasure ^ 2 = spinForm ν S c := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (continuous_weightedSpin S c).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact integral_norm_sq_spin_sum ht S c

/-- Row sums inside one tile cost at most Xₙ. The factor n³ bounding
the number of rows cancels against the normalization. -/
theorem spinForm_tile_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x) {n : ℕ} (hn : 0 < n)
    {S : Finset Site} {k : Site} (hk : ∀ x ∈ S, tileIndex n x = k)
    (c : Site → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ x ∈ S, |c x| ≤ amplitude ν n * D) :
    spinForm ν S c ≤ D^2 := by
  have hpos := amplitude_pos hg hn
  have hχ := (susceptibility_pos hg n).le
  have hrow (x : Site) (hx : x ∈ S) :
      ∑ y ∈ S, c x * c y * spinTwoPoint ν (y - x) ≤
        (amplitude ν n * D)^2 * susceptibility ν n := by
    have hd (y : Site) (hy : y ∈ S) : y - x ∈ box n :=
      sub_mem_box_of_tile ((hk x hx).trans (hk y hy).symm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_spinTwoPoint_le hg hd) (sq_nonneg _))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (hg _)
    rw [sq]
    exact ((le_abs_self _).trans_eq (abs_mul _ _)).trans
      (mul_le_mul (hc x hx) (hc y hy) (abs_nonneg _) (mul_nonneg hpos.le hD))
  calc
    spinForm ν S c ≤ (S.card : ℝ) * ((amplitude ν n * D)^2 * susceptibility ν n) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ hrow
    _ ≤ (n : ℝ)^3 * ((amplitude ν n * D)^2 * susceptibility ν n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_tile_le hn hk)
        (mul_nonneg (sq_nonneg _) hχ)
    _ = (amplitude ν n)^2 * ((n : ℝ)^3 * susceptibility ν n) * D^2 := by ring
    _ = D^2 := by rw [amplitude_sq_mul hg hn, one_mul]

/-- The L² triangle inequality keeps the original coupling between
different tiles. The estimate is uniform in the finite truncation. -/
theorem lpNorm_weightedSpin_le (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) {n : ℕ} (hn : 0 < n)
    (S : Finset Site) (c D : Site → ℝ) (hs : Summable D) (hD : ∀ k, 0 ≤ D k)
    (hc : ∀ x ∈ S, |c x| ≤ amplitude ν n * D (tileIndex n x)) :
    lpNorm (weightedSpin S c) 2 ν.toMeasure ≤ ∑' k, D k := by
  let K := S.image (tileIndex n)
  let T (k : Site) := S.filter fun x => tileIndex n x = k
  let V (k : Site) := weightedSpin (N := N) (T k) c
  have hmem (k : Site) : MemLp (V k) 2 ν.toMeasure :=
    (continuous_weightedSpin (T k) c).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hnorm (k : Site) : lpNorm (V k) 2 ν.toMeasure ≤ D k := by
    refine le_of_sq_le_sq ?_ (hD k)
    unfold V
    rw [lpNorm_weightedSpin_sq ht]
    apply spinForm_tile_le hg hn (k := k) (fun x hx => (Finset.mem_filter.mp hx).2) c (hD k)
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    rw [← he]
    exact hc x hx
  have he : weightedSpin (N := N) S c = ∑ k ∈ K, V k := by
    funext σ
    rw [Finset.sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to (s := S) (t := K) (g := tileIndex n)
      (fun x hx => Finset.mem_image_of_mem _ hx) (fun x => c x • (σ x).val)).symm
  rw [he]
  exact (lpNorm_sum_le (fun k _ => hmem k) (by norm_num)).trans
    ((Finset.sum_le_sum fun k _ => hnorm k).trans (hs.sum_le_tsum K fun k _ => hD k))

theorem spinForm_le (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    {n : ℕ} (hn : 0 < n) (S : Finset Site) (c D : Site → ℝ)
    (hs : Summable D) (hD : ∀ k, 0 ≤ D k)
    (hc : ∀ x ∈ S, |c x| ≤ amplitude ν n * D (tileIndex n x)) :
    spinForm ν S c ≤ (∑' k, D k)^2 := by
  rw [← lpNorm_weightedSpin_sq ht]
  exact pow_le_pow_left₀ lpNorm_nonneg (lpNorm_weightedSpin_le ht hg hn S c D hs hD hc) _

/-- In particular the pressure quadratic form with absolute coefficients
is controlled by a fixed Schwartz seminorm, uniformly in the lattice mesh. -/
theorem spinForm_sample_le (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (a : Spacing) (S : Finset Site) (f : RealTest) (t : ℝ) :
    spinForm ν S (fun x => |t * (amplitude ν (meshRadius a) * f (latticePoint a.val x))|) ≤
      (|t| * ((∑' k, blockWeight k) * (2^4 * testSize f)))^2 := by
  let D (k : Site) := |t| * (blockWeight k * (2^4 * testSize f))
  have hs := summable_blockWeight.mul_right (2^4 * testSize f)
  have hD (k : Site) : 0 ≤ D k :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (blockWeight_pos k).le
      (mul_nonneg (by positivity) (apply_nonneg testSize f)))
  have he : ∑' k, D k = |t| * ((∑' k, blockWeight k) * (2^4 * testSize f)) := by
    unfold D
    rw [hs.tsum_mul_left, summable_blockWeight.tsum_mul_right]
  rw [← he]
  apply spinForm_le ht hg (meshRadius_pos a) S _ D (hs.mul_left _) hD
  intro x _
  have hp := amplitude_pos hg (meshRadius_pos a)
  rw [abs_abs, abs_mul, abs_mul, abs_of_pos hp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sample_le a x f)
    (abs_nonneg t)) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
