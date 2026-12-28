module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Meeting

/-! Relative decay of the second harmonic buys half its exponent
above three halves for the ordinary susceptibility. The change from
axial values to box sums uses the lower estimate only at the inner end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical StatisticalMechanics.PhaseDiagram NonGaussian.Budget
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity)

variable {β c D M : ℝ} {i j : ℕ}

private theorem log_density (hb : β ∈ Set.Ioc 0 betaChi) (i : ℕ) :
    Real.logb 2 (boxDensity (XY.freeState β) (2^i)) = dyadicLog (X β) i - 3*i := by
  change Real.logb 2 (X β (2^i) / (((2^i : ℕ) : ℝ)^3)) = _
  rw [Nat.cast_pow, Nat.cast_two, Real.logb_div (positive hb _).ne' (by positivity),
    Real.logb_pow, logb_two_pow, Nat.cast_ofNat]
  rfl

theorem Meeting.gain (h : Meeting D) (hc : 0 < c) (hd : Density D c)
    (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (hij : i + h.L ≤ j)
    (hw : (2 : ℝ)^j * m β ≤ D) :
    3 * ((j : ℝ)-i) + (logRatio β i - logRatio β j) ≤
      2 * (dyadicLog (X β) j - dyadicLog (X β) i) +
        (5 * Real.logb 2 h.K + 2 * (Real.logb 2 pointDecayConstant - Real.logb 2 c)) := by
  have hβ := in_band hb
  have hp (k : ℕ) : 0 < g β k := free_axial_pos hβ.1 _
  have hm (k : ℕ) : 0 < boxDensity (XY.freeState β) (2^k) :=
    div_pos (positive hβ _) (by positivity)
  have hd' (k : ℕ) := relative_pos hβ.1 k
  have hc' := pointDecayConstant_pos
  have hu : g β j ≤ pointDecayConstant * boxDensity (XY.freeState β) (2^j) :=
    Record.Axis.regular_upper (free_regular hβ) (one_le_pow₀ one_le_two)
  have hl : c * boxDensity (XY.freeState β) (2^i) ≤ g β i :=
    hd β hb _ (one_le_pow₀ one_le_two) (by
      simpa only [Nat.cast_pow,Nat.cast_two] using
        dyadic_mono hβ (show i ≤ j by omega) hw)
  have h₁ := Real.logb_le_logb_of_le one_lt_two (mul_pos hc (hm _)) hl
  have h₂ := Real.logb_le_logb_of_le one_lt_two (hp _) hu
  rw [Real.logb_mul hc.ne' (hm _).ne', log_density hβ] at h₁
  rw [Real.logb_mul hc'.ne' (hm _).ne', log_density hβ] at h₂
  have hK := h.pos
  have hi := hp i
  have hj := hp j
  have h₃ := Real.logb_le_logb_of_le one_lt_two
    (mul_pos (sq_pos_of_pos hi) (hd' i)) (h.pair hb hij hw)
  rw [Real.logb_mul (by positivity) (hd' i).ne',Real.logb_mul (by positivity) (hd' j).ne',
    Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_pow,
    Real.logb_div (by positivity) (by positivity),logb_two_pow,logb_two_pow] at h₃
  push_cast at h₃
  unfold logRatio
  linarith only [h₁,h₂,h₃]

theorem Meeting.lower_of_rate (h : Meeting D) (hc : 0 < c) (hd : Density D c)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j →
      (2 : ℝ)^j * m β ≤ D → δ * ((j : ℝ) - i) - M ≤ logRatio β i - logRatio β j) :
    ∃ A, Lower D (3/2 + δ/2) A := by
  let p := 3/2 + δ/2
  let B := 5 * Real.logb 2 h.K + 2 * (Real.logb 2 pointDecayConstant - Real.logb 2 c)
  refine ⟨max ((B + M)/2) (p * h.L), fun β hb i j hij hw => ?_⟩
  rcases le_or_gt (i+h.L) j with hl | hl
  · have hx := h.gain hc hd hb hl hw
    have hb' := le_max_left ((B+M)/2) (p*h.L)
    change p * ((j : ℝ)-i) - _ ≤ _
    unfold B p at *
    linarith only [hx,hb',he β hb i j hij hw]
  · have hm := dyadicLog_mono (positive (in_band hb)) (mono (in_band hb)) hij
    have hu : (j : ℝ) - i ≤ h.L := sub_le_iff_le_add'.mpr
      ((Nat.cast_le.mpr hl.le).trans_eq (Nat.cast_add ..))
    exact (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hu (by unfold p; positivity : 0 ≤ p)).trans
      (le_max_right ..))).trans (sub_nonneg.mpr hm)

/-- Bounded growth of the harmonic ratio already suffices for the
non-strict lower power used in the return argument. -/
theorem Meeting.three_halves (h : Meeting D) (hc : 0 < c) (hd : Density D c)
    (hcomp : Comparison D M) : ∃ A, Lower D (3/2) A := by
  have hu := h.lower_of_rate hc hd (M := M) (δ := 0) le_rfl (by
    intro β hb i j hij hw
    linarith only [hcomp β hb i j hij hw])
  simpa only [zero_div,add_zero] using hu

theorem lower_of_density (hd : Density D c) (hc : 0 < c) (h : Meeting D)
    (hM : 0 ≤ M) (hcomp : Comparison D M) (hp : NoPlateau) :
    ∃ δ A : ℝ, 0 < δ ∧ Lower D (3/2+δ) A := by
  obtain ⟨δ,hδ,he⟩ := hcomp.decay hM hp
  obtain ⟨A,hA⟩ := h.lower_of_rate hc hd hδ.le he
  exact ⟨δ/2,A,half_pos hδ,hA⟩

theorem lower (hw : Wire.Input) (h : Meeting D)
    (hM : 0 ≤ M) (hcomp : Comparison D M) (hp : NoPlateau) :
    ∃ δ A : ℝ, 0 < δ ∧ Lower D (3/2+δ) A := by
  obtain ⟨c,hc,hd⟩ := hw.density D
  exact lower_of_density hd hc h hM hcomp hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
