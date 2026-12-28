module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutDecay
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

/-! A finite cut compared to the limiting mass. The cut of radius r
advances the axial comparison by r + 1 lattice steps. In the limit
the loss on that block is exactly exp (-(r + 1) m). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open scoped Topology

variable {β D : ℝ} {R : ℕ}

theorem in_band (hβ : β ∈ Set.Icc (betaChi / 2) betaChi) : β ∈ Set.Ioc 0 betaChi :=
  ⟨(half_pos NonGaussian.Threshold.betaChi_pos).trans_le hβ.1, hβ.2⟩

/-- Convexity of the log of the axial correlation supplies the reverse
of the mass estimate, with the logarithmic decrease at the initial site. -/
theorem axial_ge_exp_drop (hβ : β ∈ Set.Ioc 0 betaChi) (n k : ℕ) :
    Real.exp (-(k : ℝ) * logDrop β n) * axial (XY.freeState β) n ≤
      axial (XY.freeState β) (n + k) := by
  have hp := free_axial_pos hβ.1
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (hp n)) (hp _),
    Real.log_mul (Real.exp_pos _).ne' (hp n).ne', Real.log_exp]
  induction k with
  | zero => simp
  | succ k ih =>
    have h := logDrop_antitone hβ (Nat.le_add_right n k)
    change Real.log (axial (XY.freeState β) (n+k)) -
      Real.log (axial (XY.freeState β) (n+k+1)) ≤ logDrop β n at h
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith only [h, ih]

/-- The exponential loss per block is a lower bound on the actual
free-state cut ratio, also on the subcritical side. -/
theorem exp_le_cut (hβ : β ∈ Set.Ioc 0 betaChi) (r : ℕ) :
    Real.exp (-((r : ℝ) + 1) * m β) ≤ Cut.ratio β (XY.freeState β) r := by
  have hc : Cut.Bound β (XY.freeState β) := by
    rw [XY.freeState_eq_isotropic hβ.1.le (uniqueIsotropic_two hβ.1)]
    exact Threshold.isotropic_bound (by decide) hβ.1
  apply le_of_tendsto' (((tendsto_logDrop hβ).const_mul (-((r : ℝ) + 1))).rexp)
  intro n
  apply le_of_mul_le_mul_right _ (free_axial_pos hβ.1 n)
  have hl := axial_ge_exp_drop hβ n (r + 1)
  rw [Nat.cast_succ] at hl
  refine hl.trans (hc.step hβ.1.le ?_ ?_)
  · intro hx
    have hv := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).2
    rw [Pi.single_eq_same] at hv
    omega
  · intro x hx
    have hv := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).2
    refine ((free_regular hβ).le_axial _ 0).trans ((free_regular hβ).axial_antitone ?_)
    rw [Pi.sub_apply, Pi.single_eq_same]
    omega

/-- Summing all the interior cuts yields a uniform linear lower bound
on the whole closed mass window, with no criticality assumption. -/
theorem linear (hβ : β ∈ Set.Ioc 0 betaChi) (hR : (R : ℝ) * m β ≤ D) :
    Real.exp (-D) / (12 * Real.exp 2 * betaChi / ((2 : ℕ+) : ℝ)) * R ≤
      susceptibility (XY.freeState β) R := by
  have hpos := NonGaussian.Threshold.betaChi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  have ht (r : ℕ) (hr : r ∈ Finset.range R) :
      Real.exp (-D) ≤ Cut.ratio β (XY.freeState β) r := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_le_cut hβ r)
    rw [neg_mul, neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hr)
      (m_nonneg hβ)).trans hR
  have hg := (free_regular hβ).nonneg
  have hl := (Finset.sum_le_sum ht).trans (Cut.sum_ratio_le hβ.1.le hg R)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (R : ℝ)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hβ.2 (by positivity)) (by positivity))
    (susceptibility_pos hg R).le)

/-- The two ends of every crossing bond are at distance at least R.
This gives the ordinary, single-site part of the pole lower bound. -/
theorem axial_cut (hβ : β ∈ Set.Ioc 0 betaChi) (hR : 1 ≤ R) :
    Real.exp (-((R : ℝ) + 1) * m β) ≤
      (2808 * betaChi * Real.exp 2) * (R : ℝ)^2 * axial (XY.freeState β) R := by
  have hs := free_regular hβ
  have hp := hs.axial_nonneg R
  have hmass : Cut.mass (XY.freeState β) R ≤
      1404 * (R : ℝ)^2 * (2 * axial (XY.freeState β) R) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * axial (XY.freeState β) R) ?_).trans ?_
    · intro e he
      obtain ⟨_, ⟨a,ha⟩, b,hb⟩ := Decay.Current.mem_crossing_box he
      rw [Cut.edgeSum, sub_zero, sub_zero, two_mul]
      exact add_le_add ((hs.le_axial _ a).trans (hs.axial_antitone ha))
        ((hs.le_axial _ b).trans (hs.axial_antitone hb))
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Decay.Current.crossing_box_card hR) (by positivity)
  refine (exp_le_cut hβ R).trans ?_
  have hb := hβ.1
  have hu := mul_le_mul_of_nonneg_left hmass
    (by positivity : 0 ≤ 2 * β * Real.exp 2 / ((2 : ℕ+) : ℝ))
  refine hu.trans ?_
  norm_num
  exact (show 2 * β * Real.exp 2 / 2 * (1404 * (R : ℝ)^2 * (2 * axial (XY.freeState β) R)) =
    (2808 * β * Real.exp 2) * (R : ℝ)^2 * axial (XY.freeState β) R by ring).trans_le
      (by gcongr; exact hβ.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
