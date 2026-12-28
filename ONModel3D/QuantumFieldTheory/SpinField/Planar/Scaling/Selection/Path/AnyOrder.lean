module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Solution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.AlongCost
import Mathlib.Tactic.Positivity

/-! Uniform comparison for every sufficiently short absolutely continuous
control. The length threshold depends only on the order, the coefficient
bounds and the common field estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set Meet
open scoped Topology ENNReal

variable {ι E T F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ → Type*} [∀ r, NormedAddCommGroup (U r)] [∀ r, NormedSpace ℝ (U r)]
    {W : T → E →L[ℝ] F} {D : T → E →L[ℝ] E}
    {l : Filter ι} {w : ι → ℝ} {g : ι → FormalMultilinearSeries ℝ E E}

theorem partialSum_zero (p : FormalMultilinearSeries ℝ E F) (k : ℕ) :
    p.partialSum (k+1) 0 = origin p := by
  have h (j : ℕ) : p (j+1) (fun _ => 0) = 0 := (p _).map_coord_zero 0 rfl
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ', h, Finset.sum_const_zero,
    zero_add, origin]

theorem multiple_pow {p : ι → FormalMultilinearSeries ℝ E F} (h : Multiple l w p g) (N : ℕ) :
    Multiple l (fun i => w i ^ N) p g := by
  obtain ⟨A, hA, he⟩ := h
  refine ⟨A, hA, fun j m => ?_⟩
  simpa only [pow_mul] using he j (N * m)

theorem Operator.Bounds.mono {A : Operator E U} {B C : ℝ} (h : A.Bounds B) (hBC : B ≤ C) :
    A.Bounds C where
  table r hr s hs z hz :=
    ⟨(h.table r hr s hs z hz).1, (h.table r hr s hs z hz).2.trans
      (div_le_div_of_nonneg_right hBC (sub_nonneg.mpr hs.2.le))⟩
  drift z hz := ⟨(h.drift z hz).1, (h.drift z hz).2.trans hBC⟩

variable [CompleteSpace E] [CompleteSpace F]
    {Y : ι → FormalMultilinearSeries ℝ E T} {q : ι → FormalMultilinearSeries ℝ E F}
    {p : FormalMultilinearSeries ℝ T (E →L[ℝ] F)}
    {b : FormalMultilinearSeries ℝ T (E →L[ℝ] E)} {a : T} {R R' : ℝ≥0∞}

/-- Only the original coefficient congruences are needed, at an arbitrary
order of accuracy in the visit speed. The quantifier over controls follows
the uniform choice of the cutoff and of the visit neighborhood. -/
theorem short_of_coefficients {A : Operator E U} {B : ℝ}
    (hA : A.Bounds B) (hW : HasFPowerSeriesOnBall W p a R)
    (hD : HasFPowerSeriesOnBall D b a R') (hY : BoundedCoeff l Y)
    (hu : Tendsto (fun i => origin (Y i)) l (𝓝 a)) (hg : BoundedCoeff l g)
    (hm : Multiple l w (fun i => (q i).derivSeries - substitute p a (Y i)) g)
    (hm' : Multiple l w (fun i => (g i).derivSeries - substitute b a (Y i)) g)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ w i)
    (hz : Tendsto (fun i => origin (g i)) l (𝓝 0)) (k N : ℕ) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ i in l, ∀ P : Flow E U,
      Evaluation P (k+1) (Y i) (q i) (g i) W D → P.Solution A →
        Travel.length P.velocity < δ → P.Short A (k+1) C (w i ^ N) := by
  have hz' : Tendsto (fun i => (g i).partialSum (k+2) 0) l (𝓝 0) := by
    simpa only [partialSum_zero] using hz
  have hw' : Tendsto (fun i => w i ^ (N+1)) l (𝓝 0) := by
    simpa only [zero_pow (Nat.succ_ne_zero N)] using hw.pow (N+1)
  obtain ⟨C, hC, r, hr, hu'⟩ := uniform_defect hW hY hu (multiple_pow hm (N+1)) hg hw' hz'
  obtain ⟨M, hM, s, hs, hv⟩ := uniform_defect hD hY hu (multiple_pow hm' (N+1)) hg hw' hz'
  let K := max B (C + M)
  have hK : 0 < K := (add_pos hC hM).trans_le (le_max_right _ _)
  refine ⟨K, hK, min (min r s) (1 / (16 * K)), by positivity, ?_⟩
  filter_upwards [hu', hv, hn, hw.eventually_le_const zero_lt_one] with i hi hj hi' hi'' P he hp hL
  obtain ⟨hL', hL''⟩ := lt_min_iff.mp hL
  have hshort := (lt_div_iff₀' (show 0 < 16 * K by positivity)).mp hL''
  refine ⟨hp, hK, pow_nonneg hi' _, hshort, hA.mono (le_max_left _ _), ?_⟩
  intro η hη t ht
  have ht' := (hp.path.bound ht).trans_lt hL'
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
  have hb := add_le_add ((he.project hη ht).trans (hi _ ht₁)) (hj _ ht₂)
  rw [← add_mul] at hb
  rw [Row.defect, Row.defect, he.drift, he.last t ht]
  refine hb.trans (mul_le_mul (le_max_right _ _) (add_le_add_right ?_ _) (by positivity) hK.le)
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hi' hi'' (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
