module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Brick
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Instance

/-! The currents of the time bonds over a rectangular block of sites. Two blocks
which are mirror images in a plane parallel to the time axis have a nonnegative
correlation, so the mean square at least doubles when a lateral side doubles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram
open Twist (link Label corr reflect level vec continuous_link integral_link_mul link_reflect)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {a : Fin 3 → ℕ} {b : Fin 3}


/-- The total current of the time bonds which start in a finite set. -/
def blockCurrent (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (P : Finset Site)
    (σ : SpinConfiguration N) : ℝ := ∑ x ∈ P, link β T (0, true) x σ

theorem continuous_blockCurrent (P : Finset Site) : Continuous (blockCurrent β T P) :=
  continuous_finsetSum _ fun _ _ => continuous_link _ _ _ _

/-- The label of a time bond. -/
abbrev timeLabel : Label := (false, (0, true))

theorem integral_block_mul (ht : IsTranslationInvariant ν) (P Q : Finset Site) :
    (∫ σ, blockCurrent β T P σ * blockCurrent β T Q σ ∂ν.toMeasure) =
      ∑ x ∈ P, ∑ y ∈ Q, corr β ν (fun _ => T) timeLabel timeLabel (y - x) := by
  have hi (x y : Site) : Integrable (fun σ => link β T (0, true) x σ * link β T (0, true) y σ)
      ν.toMeasure := Twist.integrable ((continuous_link _ _ _ _).mul (continuous_link _ _ _ _))
  simp only [blockCurrent, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact Finset.sum_congr rfl fun y _ =>
    integral_link_mul (A := fun _ => T) ht timeLabel timeLabel x y

/-- The mean square of the current of a block. -/
def blockMean (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (a : Fin 3 → ℕ) : ℝ :=
  ∫ σ, blockCurrent β T (brick a) σ ^ 2 ∂ν.toMeasure

theorem blockMean_eq (ht : IsTranslationInvariant ν) (a : Fin 3 → ℕ) : blockMean β ν T a =
    ∑ x ∈ brick a, ∑ y ∈ brick a, corr β ν (fun _ => T) timeLabel timeLabel (y - x) := by
  rw [← integral_block_mul ht]
  exact congrArg _ (funext fun σ => sq _)

/-- The correlation of a block with the adjacent block. -/
def crossMean (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (a : Fin 3 → ℕ) (b : Fin 3) : ℝ :=
  ∑ x ∈ brick a, ∑ y ∈ brick a, corr β ν (fun _ => T) timeLabel timeLabel (y + side a b - x)

theorem blockMean_double (ht : IsTranslationInvariant ν) (a : Fin 3 → ℕ) (b : Fin 3) :
    blockMean β ν T (double a b) = 2 * blockMean β ν T a + 2 * crossMean β ν T a b := by
  have hc : ∑ x ∈ brick a, ∑ y ∈ brick a, corr β ν (fun _ => T) timeLabel timeLabel
      (y - (x + side a b)) = crossMean β ν T a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Twist.corr_symm ht, neg_sub]
  simp only [blockMean_eq ht, sum_double, Finset.sum_add_distrib, add_sub_add_right_eq_sub]
  rw [hc, crossMean]
  ring

/-- Adjacent blocks in a lateral direction are nonnegatively correlated. -/
theorem crossMean_nonneg (hr : Twist.IsMirrored ν) (hb : b ≠ 0) (a : Fin 3 → ℕ) :
    0 ≤ crossMean β ν T a b := by
  classical
  let k : ℤ := 2 * a b - 1
  let v : Twist.Dir := (b, b)
  let Q := (brick a).image fun x => x + side a b
  have hrb (x : Site) : reflect v k x b = k - x b := by
    simp only [reflect, level, vec, v, Pi.sub_apply, Pi.smul_apply, ite_true, smul_eq_mul,
      Pi.single_eq_same]
    ring
  have hro (x : Site) (l : Fin 3) (hl : l ≠ b) : reflect v k x l = x l := by
    simp [reflect, vec, v, hl]
  have hrr (x : Site) : reflect v k (reflect v k x) = x := by
    funext l
    by_cases hl : l = b
    · subst hl
      rw [hrb, hrb, sub_sub_cancel]
    · rw [hro _ l hl, hro _ l hl]
  have hQ (x : Site) (hx : x ∈ Q) : reflect v k x ∈ brick a := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    refine mem_brick.mpr fun l => ?_
    have h1 := mem_brick.mp hy l
    by_cases hl : l = b
    · subst hl
      rw [hrb]
      simp only [side, Pi.add_apply, Pi.single_eq_same, k]
      omega
    · rw [hro _ l hl]
      simpa [side, hl] using h1
  have hB (x : Site) (hx : x ∈ brick a) : reflect v k x ∈ Q := by
    refine Finset.mem_image.mpr ⟨reflect v k x - side a b, mem_brick.mpr fun l => ?_,
      sub_add_cancel _ _⟩
    have h1 := mem_brick.mp hx l
    by_cases hl : l = b
    · subst hl
      rw [Pi.sub_apply, hrb]
      simp only [side, Pi.single_eq_same, k]
      omega
    · rw [Pi.sub_apply, hro _ l hl]
      simpa [side, hl] using h1
  have ht : Twist.turn v (0, true) = (0, true) := by
    simp [Twist.turn, v, hb.symm]
  have hm (σ : SpinConfiguration N) : blockCurrent β T Q (σ ∘ reflect v k) =
      blockCurrent β T (brick a) σ := by
    refine Finset.sum_nbij' (reflect v k) (reflect v k) hQ hB (fun x _ => hrr x)
      (fun x _ => hrr x) fun x _ => ?_
    rw [← link_reflect, ht]
  have hp := hr.positive v k (⋃ x ∈ Q, {x, x + Twist.shift (0, true)})
    (Q.finite_toSet.biUnion fun x _ => by simp) (by
      refine Set.iUnion₂_subset fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have h1 := (mem_brick.mp hy b).1
      have h2 : (y + side a b) b = y b + a b := by simp [side]
      have h3 : (y + side a b + Twist.shift (0, true)) b = y b + a b := by
        rw [Pi.add_apply, h2]
        simp [Twist.shift, hb]
      rintro z (rfl | rfl)
      · simp only [Set.mem_ofPred_eq, level, v, k, h2]
        omega
      · simp only [Set.mem_ofPred_eq, level, v, k, h3]
        omega) (blockCurrent β T Q)
    ⟨(continuous_blockCurrent Q).measurable,
      (continuous_blockCurrent Q).memLp_of_hasCompactSupport (.of_compactSpace _), fun σ τ he =>
      Finset.sum_congr rfl fun x hx => by
        have h1 : σ x = τ x := he _ (Set.mem_iUnion₂.mpr ⟨x, hx, by simp⟩)
        have h2 : σ (x + Twist.shift (0, true)) = τ (x + Twist.shift (0, true)) :=
          he _ (Set.mem_iUnion₂.mpr ⟨x, hx, by simp⟩)
        simp only [link, h1, h2]⟩
  simp only [hm] at hp
  have hs := integral_block_mul (β := β) (T := T) hr.stationary (brick a) Q
  simp only [mul_comm (blockCurrent β T (brick a) _)] at hs
  rw [hs] at hp
  refine hp.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  exact Finset.sum_image (add_left_injective (side a b)).injOn

theorem two_mul_blockMean_le (hr : Twist.IsMirrored ν) (hb : b ≠ 0) (a : Fin 3 → ℕ) :
    2 * blockMean β ν T a ≤ blockMean β ν T (double a b) := by
  rw [blockMean_double hr.stationary]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (crossMean_nonneg hr hb a))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
