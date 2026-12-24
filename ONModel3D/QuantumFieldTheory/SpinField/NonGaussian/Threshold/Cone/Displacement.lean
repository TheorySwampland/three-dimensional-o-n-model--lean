module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell

/-! The reflected displacement estimate controls the transverse
error in the two windows of embedding/association/peak.md (5)–(6).
Choose the width before either radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone

open MeasureTheory
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {u v : ℕ} {x w : Site}

/-- At distances comparable to v a small displacement costs at most
a constant times its relative size, in units of the outer box mass. -/
theorem displacement (hν : IsFreeBoundaryState β ν) (hv : 16 ≤ v)
    (hx : 3 / 4 * (v : ℝ) ≤ ‖x‖) (hw : ‖w‖ ≤ (v : ℝ) / 40) :
    |twoPoint ν (x+w) - twoPoint ν x| ≤
      (5 * 16 * pointDecayConstant * 32^3) * (‖w‖ / (v : ℝ)) *
        (boxSum ν v / (v : ℝ)^3) := by
  let t := v / 16
  let b := v / 8
  have ht : 0 < t := by unfold t; omega
  have htb : (t : ℝ) < b := by exact_mod_cast (show t < b by unfold t b; omega)
  have hsmall : 8 * (b : ℝ) ≤ v := by exact_mod_cast (show 8 * b ≤ v by unfold b; omega)
  have hlarge : (v : ℝ) ≤ 16 * b := by exact_mod_cast (show v ≤ 16 * b by unfold b; omega)
  have hM (y : Site) (hy : (b : ℝ) ≤ dist y 0) : twoPoint ν y ≤ axial ν t := by
    apply twoPoint_le_axial_of_notMem hν
    rw [dist_zero_right] at hy
    exact fun he => (htb.trans_le hy).not_ge (Critical.mem_box_norm.mp he)
  have hdist : 4 * (b : ℝ) + 10 * dist w 0 ≤ dist x 0 := by
    rw [dist_zero_right,dist_zero_right]
    linarith only [hx,hw,hsmall]
  obtain ⟨hr,hs,_⟩ := reflected hν
  have h := Critical.spinTwoPoint_displacement hr hs (twoPoint_nonneg hν)
    (axial_nonneg hν t) hM hdist
  rw [dist_zero_right] at h
  have hu : axial ν t ≤ pointDecayConstant * 32^3 * (boxSum ν v / (v : ℝ)^3) := by
    simpa only [Nat.cast_ofNat] using axial_upper_of_le_mul hν (M := 32) ht
      (show t ≤ v by unfold t; omega) (show v ≤ 32*t by unfold t; omega)
  have hpos : 0 < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd := div_le_div_of_nonneg_left (axial_nonneg hν t) (by positivity : 0 < (v : ℝ) / 16)
    (show (v : ℝ) / 16 ≤ (b : ℝ) + 1 by linarith only [hlarge])
  refine h.trans ?_
  calc
    _ ≤ 5 * ‖w‖ * ((pointDecayConstant * 32^3 * (boxSum ν v / (v : ℝ)^3)) / (v / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hd.trans (div_le_div_of_nonneg_right hu (by positivity)))
        (by positivity)
    _ = _ := by ring

/-- A single positive width makes the displacement error as small as
prescribed at both the inner and the outer scale. -/
theorem exists_width (hν : IsFreeBoundaryState β ν) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/100 ∧ ∀ v : ℕ, 16 ≤ v →
      a * (boxSum ν v / (v : ℝ)^3) ≤ axial ν v →
      ∀ u : ℕ, u ≤ v → ∀ x w : Site, 3 / 4 * (v : ℝ) ≤ ‖x‖ → ‖w‖ ≤ 2 * θ * u →
        |twoPoint ν (x+w) - twoPoint ν x| ≤ d * ((u : ℝ) / v) * axial ν v := by
  let K := 5 * 16 * pointDecayConstant * 32^3
  have hK : 0 < K := by have := pointDecayConstant_pos; unfold K; positivity
  let θ := min (1/100 : ℝ) (d * a / (2 * K))
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1/100 := min_le_left _ _
  have hcost : K * (2 * θ) ≤ d * a := by
    rw [← mul_assoc,mul_comm K 2]
    exact (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨θ,hθ,hθ',?_⟩
  intro v hv hlow u huv x w hx hw
  have hsize : ‖w‖ ≤ (v : ℝ) / 40 := by
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huv) (by positivity : 0 ≤ 2 * θ)
    linarith only [hw,h,mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg (α := ℝ) v),
      Nat.cast_nonneg (α := ℝ) v]
  have hm := (div_nonneg (boxSum_pos hν v).le (by positivity : 0 ≤ (v : ℝ)^3))
  refine (displacement hν hv hx hsize).trans ?_
  calc
    _ ≤ K * ((2 * θ * u) / v) * (boxSum ν v / (v : ℝ)^3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hw (by positivity)) hK.le) hm
    _ = K * (2 * θ) * ((u : ℝ) / v) * (boxSum ν v / (v : ℝ)^3) := by ring
    _ ≤ d * a * ((u : ℝ) / v) * (boxSum ν v / (v : ℝ)^3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (by positivity)) hm
    _ = d * ((u : ℝ) / v) * (a * (boxSum ν v / (v : ℝ)^3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone
