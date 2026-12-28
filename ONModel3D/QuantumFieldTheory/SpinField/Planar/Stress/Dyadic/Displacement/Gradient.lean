module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Gradient

/-!
# A single gradient bound in all lattice directions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Shell.Slide (ratioCost ratioCost_pos)

theorem mirror_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (s : ℕ) :
    mirror ν X s = Real.sqrt (Shell.Slide.pair ν 2 (s:ℤ) X X) := by
  unfold mirror Shell.Slide.pair Shell.Slide.raw Shell.Slide.flip
  simp only [Normal.reflect, Normal.axis_mirror]
  rfl

/-- The lower-side transverse estimate applies to every square-integrable
local reading by simultaneous truncation of both translates. -/
theorem transverse (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    {i : Fin 3} (hi : 2 ≠ i) {h d : ℕ} (hr : r ≤ h) (hd : 0 < d)
    (hp : ratioCost * d ≤ s - h) :
    mirror ν (incr (step i) X) s ≤ (1 / (16 * d)) * mirror ν X h := by
  have hs : h < s := by
    have := (Nat.mul_pos ratioCost_pos hd).trans_le hp
    omega
  refine le_of_tendsto_of_tendsto (tendsto_difference hν hX s (step i))
    ((Shell.tendsto_mirror_cut hν hX.measurable hX.memLp h).const_mul _) ?_
  filter_upwards with j
  let Y := orbitCut X j
  have hl : Shell.Slide.Local (Shell.Slide.lower 2 h) Y := by
    refine ⟨orbitCut_bounded hX.measurable j, (box r : Set Site), (box r).finite_toSet,
      ?_, orbitCut_dependsOn hX.dependsOn j⟩
    intro x hx
    exact (coord_le hx 2).2.trans (Int.ofNat_le.mpr hr)
  have hg := Shell.Slide.gradient_lower (Threshold.reflected hν).1 hi hl
    (Nat.zero_lt_one) hd hp
  rw [Nat.cast_one, Nat.cast_one, show (h : ℤ) + ↑(s - h) = (s : ℤ) by omega] at hg
  have hb := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hb
  change mirror ν (incr _ Y) s ≤ (1 / (16 * d)) * mirror ν Y h
  rw [mirror_pair, mirror_pair]
  exact hb

/-- A common constant including the short-range regime. -/
def stepCost : ℝ := 2 * (ratioCost : ℝ)

theorem stepCost_one : 1 ≤ stepCost := by
  have hr : 1 ≤ (ratioCost : ℝ) := by exact_mod_cast ratioCost_pos
  unfold stepCost
  linarith

theorem stepCost_pos : 0 < stepCost := zero_lt_one.trans_le stepCost_one

private theorem cost_div {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (h : p ≤ 2 * ratioCost * d) : (1:ℝ) / (16 * d) ≤ stepCost / p := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_left_comm stepCost]
  have hp' : (p : ℝ) ≤ stepCost * d := by unfold stepCost; exact_mod_cast h
  have := stepCost_pos
  exact hp'.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem gradient (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    {h : ℕ} (hr : r ≤ h) (hs : h < s) (i : Fin 3) :
    mirror ν (incr (step i) X) s ≤ stepCost / ((s - h : ℕ) : ℝ) * mirror ν X h := by
  by_cases hi : 2 = i
  · subst i
    exact (normal hν hX hr hs).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right stepCost_one (Nat.cast_nonneg _)) (mirror_nonneg ..))
  let p := s - h
  have hp : 0 < p := Nat.sub_pos_of_lt hs
  by_cases hlarge : ratioCost ≤ p
  · let d := p / ratioCost
    have hd : 0 < d := Nat.div_pos hlarge ratioCost_pos
    have hd' : ratioCost * d ≤ p := Nat.mul_div_le p ratioCost
    have hup : p < ratioCost * (d+1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hm := Nat.add_lt_add_right (Nat.mod_lt p ratioCost_pos) (ratioCost*d)
      exact (Nat.mod_add_div p ratioCost).symm.trans_lt hm
    have hpd : p ≤ 2 * ratioCost * d := by
      have := Nat.mul_le_mul_left ratioCost (show d+1 ≤ 2*d by omega)
      rw [← mul_assoc, mul_comm ratioCost 2] at this
      exact hup.le.trans this
    exact (transverse hν hX hi hr hd hd').trans
      (mul_le_mul_of_nonneg_right (cost_div hp hd hpd) (mirror_nonneg ..))
  · have hu := step_mem i
    have h₁ := shift_le hν hX hr (show h + 1 ≤ s from hs) hu
    have h₂ := mirror_antitone hν hX hr hs.le
    have h₃ : (2 : ℝ) ≤ stepCost / (p : ℝ) := by
      rw [le_div_iff₀ (by positivity), stepCost]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hlarge)) (by norm_num)
    refine (sub_le hν ((hX.move hν hu).enlarge (by omega : r + 1 ≤ s))
      (hX.enlarge (hr.trans hs.le))).trans ?_
    exact (add_le_add h₁ h₂).trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right h₃ (mirror_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
