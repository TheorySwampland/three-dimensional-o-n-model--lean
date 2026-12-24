module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis

/-! Pointwise near-leg bounds and the square special case of
large-charge/pointmirror.md (8). No division by a smaller scale
magnetic reading occurs in this case. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Bridge Dipole
open Dipole.Label (Far)
open Qualification (amplitude)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {x y u v : Site}

theorem coordinate (h : Far r x y) : ∃ i, r ≤ ((x-y) i).natAbs := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x y
  refine ⟨i,Nat.cast_le (α := ℝ) |>.mp ?_⟩
  rw [← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at hi
  rw [Pi.sub_apply,← hi]
  exact h

theorem magnetic (hν : IsFreeBoundaryState betaChi ν) (h : Far r x y) :
    twoPoint ν (x-y) ≤ axial ν r :=
  twoPoint_le_axial_of_norm hν (by rw [← dist_eq_norm]; exact h)

theorem charge (hν : IsFreeBoundaryState betaChi ν) (h : Far r x y) :
    Charge.kernel ν (x-y) ≤ Charge.axial ν r := by
  obtain ⟨i,hi⟩ := coordinate h
  exact (Charge.kernel_le_axial hν _ i).trans (Charge.axial_antitone hν hi)

theorem center (hν : IsFreeBoundaryState betaChi ν) (x u v : Site) :
    fourPoint ν x x u v = fourPoint ν 0 0 (u-x) (v-x) := by
  rw [ResidencePower.fourPoint_shift hν,ResidencePower.fourPoint_shift hν,zero_sub,
    neg_sub,sub_sub_sub_cancel_right]

theorem local_pair (hν : IsFreeBoundaryState betaChi ν) (hu : Far r u x) (hv : Far r v x) :
    fourPoint ν x x u v ≤ 4 * amplitude ν (r/4) * (twoPoint ν (u-x) + twoPoint ν (v-x)) := by
  rw [center hν,free_unique hν free_at_chi]
  exact Residence.point_bound_of_axis (fun h => Charge.twoPoint_axis_le free_at_chi h)
    ((coordinate hu).imp fun _ hh => (Nat.mul_div_le r 4).trans hh)
    ((coordinate hv).imp fun _ hh => (Nat.mul_div_le r 4).trans hh)

theorem local_upper (hν : IsFreeBoundaryState betaChi ν) (hu : Far r u x) (hv : Far r v x) :
    fourPoint ν x x u v ≤ 8 * amplitude ν (r/4) * axial ν r := by
  refine (local_pair hν hu hv).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (magnetic hν hu) (magnetic hν hv))
    (mul_nonneg (by norm_num) (Qualification.amplitude_pos hν _).le)).trans_eq (by ring)

private theorem shift_mixed (x y u v : Site) :
    mixed (XY.freeState betaChi) x y u v = Residence.six betaChi (v-u) (x-u) (y-u) := by
  have h := integral_translate u (XY.freeState betaChi)
    (Residence.continuous_sixReading (v-u) (x-u) (y-u))
  rw [(translationInvariant_iff _).mp state_at_chi.stationary u] at h
  simpa only [Residence.six,Residence.sixReading,mixed,shift,add_zero,add_sub_cancel] using h.symm

theorem square (hν : IsFreeBoundaryState betaChi ν)
    (hxy : Far r x y) (huv : Far r u v) (hxv : Far r x v) (hyu : Far r y u)
    (he : twoPoint ν (x-y) = axial ν r) :
    mixed ν x y u v ≤ 66 * amplitude ν (r/4)^2 * axial ν r := by
  rw [free_unique hν free_at_chi] at he ⊢
  let μ := XY.freeState betaChi
  let A := axial μ r
  let B := amplitude μ (r/4)
  have ha : 0 < A := axial_pos free_at_chi _
  have hb : 0 < B := Qualification.amplitude_pos free_at_chi _
  have hp := Threshold.betaChi_pos.le
  rw [shift_mixed]
  apply le_of_mul_le_mul_right _ ha
  have ht := Residence.six_upper (β := betaChi) (v-u) (x-u) (y-u)
  rw [sub_sub_sub_cancel_right,← twoPoint_eq,he] at ht
  refine ht.trans ?_
  have hk : Charge.kernel μ (x-y) ≤ B^2 := by
    unfold B amplitude
    rw [Real.sq_sqrt (Charge.axial_nonneg free_at_chi _)]
    exact charge free_at_chi (hxy.mono (Nat.div_le_self _ _))
  have hw : fourPoint μ (x-u) 0 (y-u) (v-u) ≤ 2*A^2 := by
    have hw := sub_nonneg.mp (deficit_nonneg hp (x-u) 0 (y-u) (v-u))
    rw [sub_zero,sub_zero,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hw
    refine hw.trans ?_
    have h' (a b : Site) (h : Far r a b) : spinTwoPoint μ (a-b) ≤ A := magnetic free_at_chi h
    exact (add_le_add
      (mul_le_mul (h' _ _ hxy.symm) (h' _ _ huv.symm) (twoPoint_nonneg free_at_chi _) ha.le)
      (mul_le_mul (h' _ _ hxv.symm) (h' _ _ hyu) (twoPoint_nonneg free_at_chi _) ha.le)).trans_eq
        (by ring)
  have hx : fourPoint μ (x-u) (x-u) (y-u) (v-u) ≤ 8 * B * A := by
    apply local_upper free_at_chi
    · simpa only [Far,dist_sub_right] using hxy.symm
    · simpa only [Far,dist_sub_right] using hxv.symm
  have hy : fourPoint μ (y-u) (y-u) (x-u) 0 ≤ 8 * B * A := by
    apply local_upper free_at_chi
    · simpa only [Far,dist_sub_right] using hxy
    · simpa only [Far,dist_zero_left,← dist_eq_norm] using hyu
  exact (add_le_add
    (mul_le_mul hk hw (fourPoint_nonneg hp _ _ _ _) (sq_nonneg B))
    (mul_le_mul hx hy (fourPoint_nonneg hp _ _ _ _) (by positivity))).trans_eq (by
      change _ = 66 * B^2 * A * A
      ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror
end
