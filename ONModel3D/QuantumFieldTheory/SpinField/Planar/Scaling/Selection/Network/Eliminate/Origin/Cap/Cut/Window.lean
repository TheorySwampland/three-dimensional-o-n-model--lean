module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Block
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth cutoff in one coordinate acts on every compact magnetic test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut

open Critical Filter QFTInfra.Foundation
open scoped ContDiff Topology
open scoped Classical

/-- The retained part vanishes in the thinner strip and is one outside
the wider strip. The strip width is indexed by the positive integer `n + 1`. -/
def keep (n : ℕ) (x : Point 2) : ℝ :=
  Real.smoothTransition ((4 * (((n : ℝ) + 1) * x 0) ^ 2 - 1) / 3)

theorem keep_smooth (n : ℕ) : ContDiff ℝ ∞ (keep n) := by
  have h : ContDiff ℝ ∞ (fun x : Point 2 => x 0) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul ((contDiff_const.mul h).pow 2)).sub contDiff_const).div_const 3)

theorem keep_nonneg (n : ℕ) (x : Point 2) : 0 ≤ keep n x :=
  Real.smoothTransition.nonneg _

theorem keep_le_one (n : ℕ) (x : Point 2) : keep n x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem keep_zero {n : ℕ} {x : Point 2} (h : |x 0| ≤ 1 / (2 * ((n : ℝ) + 1))) :
    keep n x = 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h' : ((n : ℝ) + 1) * |x 0| ≤ 1 / 2 := by
    have hu := (le_div_iff₀ (mul_pos (by norm_num) hn)).mp h
    nlinarith only [hu]
  have hs := pow_le_pow_left₀ (mul_nonneg hn.le (abs_nonneg _)) h' 2
  apply Real.smoothTransition.zero_of_nonpos
  rw [mul_pow, sq_abs] at hs
  rw [mul_pow]
  linarith only [hs]

theorem keep_one {n : ℕ} {x : Point 2} (h : 1 / ((n : ℝ) + 1) ≤ |x 0|) :
    keep n x = 1 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h' : (1 : ℝ) ≤ ((n : ℝ) + 1) * |x 0| := by
    rw [mul_comm]
    exact (div_le_iff₀ hn).mp h
  have hs := pow_le_pow_left₀ zero_le_one h' 2
  apply Real.smoothTransition.one_of_one_le
  rw [mul_pow, sq_abs, one_pow] at hs
  rw [mul_pow]
  linarith only [hs]

theorem keep_eventually_one {x : Point 2} (hx : x 0 ≠ 0) :
    ∀ᶠ n in atTop, keep n x = 1 :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (abs_pos.mpr hx)).mono
    fun _ h => keep_one h

/-- Restrict a compact test to the complement of a strip. This operation
can be used on every slot of a magnetic polynomial. -/
def trim (n : ℕ) (f : RealTest) : RealTest :=
  if hf : HasCompactSupport ⇑f then
    (hf.mul_left (f := keep n)).toSchwartzMap ((keep_smooth n).mul (f.smooth ⊤))
  else 0

theorem trim_apply {f : RealTest} (hf : HasCompactSupport ⇑f) (n : ℕ) (x : Point 2) :
    trim n f x = keep n x * f x := by
  rw [trim, dite_eq_left hf]
  rfl

theorem trim_tsupport (n : ℕ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(trim n f) ⊆ tsupport ⇑f ∩ {x | 1 / (2 * ((n : ℝ) + 1)) ≤ |(x : Point 2) 0|} := by
  rw [tsupport]
  apply closure_minimal _ (isClosed_closure.inter
    (isClosed_le continuous_const ((continuous_apply (0 : Fin 3)).abs)))
  intro x hx
  refine ⟨subset_tsupport _ (fun h => hx (by rw [trim_apply hf, h, mul_zero])), ?_⟩
  exact le_of_not_ge fun h => hx (by rw [trim_apply hf, keep_zero h, zero_mul])

theorem trim_off_plane (n : ℕ) {f : RealTest} (hf : HasCompactSupport ⇑f)
    {x : Point 2} (hx : x ∈ tsupport ⇑(trim n f)) : x 0 ≠ 0 := by
  have h := (trim_tsupport n hf hx).2
  have hp : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  exact abs_pos.mp (hp.trans_le h)

theorem trim_compact (n : ℕ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(trim n f) :=
  HasCompactSupport.of_support_subset_isCompact hf fun _ hx =>
    (trim_tsupport n hf (subset_tsupport _ hx)).1

/-- The removed band as a test. -/
def band (n : ℕ) (f : RealTest) : RealTest := f - trim n f

theorem band_apply {f : RealTest} (hf : HasCompactSupport ⇑f) (n : ℕ) (x : Point 2) :
    band n f x = (1 - keep n x) * f x := by
  change f x - trim n f x = _
  rw [trim_apply hf, sub_mul, one_mul]

theorem band_tsupport (n : ℕ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(band n f) ⊆ tsupport ⇑f ∩ {x | |(x : Point 2) 0| ≤ 1 / ((n : ℝ) + 1)} := by
  rw [tsupport]
  apply closure_minimal _ (isClosed_closure.inter
    (isClosed_le ((continuous_apply (0 : Fin 3)).abs) continuous_const))
  intro x hx
  refine ⟨subset_tsupport _ (fun h => hx (by rw [band_apply hf, h, mul_zero])), ?_⟩
  exact le_of_not_ge fun h => hx (by rw [band_apply hf, keep_one h, sub_self, zero_mul])

theorem band_compact (n : ℕ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(band n f) :=
  HasCompactSupport.of_support_subset_isCompact hf fun _ hx =>
    (band_tsupport n hf (subset_tsupport _ hx)).1

theorem band_nonneg (n : ℕ) {g : RealTest} (hg : HasCompactSupport ⇑g)
    (hn : ∀ x, 0 ≤ g x) (x : Point 2) : 0 ≤ band n g x := by
  rw [band_apply hg]
  exact mul_nonneg (sub_nonneg.mpr (keep_le_one n x)) (hn x)

theorem band_le (n : ℕ) {g : RealTest} (hg : HasCompactSupport ⇑g)
    (hn : ∀ x, 0 ≤ g x) (x : Point 2) : band n g x ≤ g x := by
  rw [band_apply hg]
  exact mul_le_of_le_one_left (hn x) (sub_le_self _ (keep_nonneg n x))

theorem abs_trim_le (n : ℕ) {f g : RealTest} (hf : HasCompactSupport ⇑f)
    (h : ∀ x, |f x| ≤ g x) (x : Point 2) : |trim n f x| ≤ g x := by
  rw [trim_apply hf, abs_mul, abs_of_nonneg (keep_nonneg n x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (keep_le_one n x)).trans (h x)

theorem abs_band_le (n : ℕ) {f g : RealTest} (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (h : ∀ x, |f x| ≤ g x) (x : Point 2) :
    |band n f x| ≤ band n g x := by
  rw [band_apply hf, band_apply hg, abs_mul, abs_of_nonneg (sub_nonneg.mpr (keep_le_one n x))]
  exact mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr (keep_le_one n x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut
