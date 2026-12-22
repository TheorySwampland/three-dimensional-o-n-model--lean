module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.VisitLimit

/-! Move the near leg by the triangle estimate, then the far leg by
a single mirror step. The reflected extra term has two macroscopic
distances and is controlled before moving to the next plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Bridge Bridge.Arm
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Qualification (amplitude)

def loss (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i D : ℕ) :=
  8 * 32^ρ * factor * boxDensity ν D * width ν ρ i

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D : ℕ}
    {u v y : Site} {ρ : ℝ}

theorem local_estimate (hν : IsFreeBoundaryState betaChi ν) (hi : 5 ≤ i)
    (hu : (2:ℝ)^i ≤ 8*‖u‖) (hv : (2:ℝ)^i ≤ 8*‖v‖) (ρ : ℝ) :
    fourPoint ν 0 0 u v ≤ 4 * (32^ρ * width ν ρ i) * (twoPoint ν u + twoPoint ν v) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+5 := ⟨i-5,by omega⟩
  have hdist (x : Site) (hx : (2:ℝ)^(j+5) ≤ 8*‖x‖) : Dipole.Label.Far (4 * 2^j) x 0 := by
    rw [Dipole.Label.Far,dist_zero_right]
    push_cast
    rw [pow_add] at hx
    linarith only [hx]
  have ht := Mirror.local_pair hν (hdist u hu) (hdist v hv)
  rw [sub_zero,sub_zero,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at ht
  have he : (2:ℝ)^(j+5) / 2^j = 32 := by rw [pow_add]; field_simp; norm_num
  have hb := Long.Range.dyadicWeight_scale (amplitude ν) ρ (show j ≤ j+5 by omega)
  rw [he] at hb
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Long.Range.self_le_dyadicWeight ..).trans hb) (by norm_num))
    (add_nonneg (twoPoint_nonneg hν _) (twoPoint_nonneg hν _)))

theorem move_near (hν : IsFreeBoundaryState betaChi ν) (hi : 5 ≤ i)
    (hu : (2:ℝ)^i ≤ ‖u‖) (hy : Inner i y) (hv : (D:ℝ) ≤ 8*‖v‖) (hD : 0 < D) (ρ : ℝ) :
    fourPoint ν 0 0 u v ≤ loss ν ρ i D + fourPoint ν 0 0 v (-y) := by
  have hg : twoPoint ν u ≤ twoPoint ν (-y) := by
    rw [twoPoint_neg hν]
    exact (twoPoint_le_axial_of_norm hν (v := 2^i) (by simpa using hu)).trans
      (Charge.twoPoint_axis_le hν (Threshold.Window.shell_natAbs (by simpa using hy.2)))
  have ht := local_estimate hν hi (by linarith [norm_nonneg u] : (2:ℝ)^i ≤ 8*‖u‖)
    (by rw [norm_neg]; exact hy.1 : (2:ℝ)^i ≤ 8*‖-y‖) ρ
  have hwidth := width_pos hν ρ i
  have hl := ht.trans (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) (by positivity))
  have hp := twoPoint_pos hν (-y)
  have htri : fourPoint ν 0 0 u v * twoPoint ν (-y) ≤
      fourPoint ν 0 0 u (-y) * twoPoint ν v + fourPoint ν 0 0 v (-y) * twoPoint ν u := by
    rw [free_unique hν free_at_chi]
    exact origin_triangle betaChi_pos.le u v (-y)
  have hn : 0 ≤ fourPoint ν 0 0 v (-y) := by
    rw [free_unique hν free_at_chi]
    exact fourPoint_nonneg betaChi_pos.le _ _ _ _
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul]
  refine htri.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hg hn))
  exact (mul_le_mul hl (point_near hν hD hv) (twoPoint_nonneg hν _)
    (by positivity)).trans_eq (by unfold loss; ring)

theorem move_far (hν : IsFreeBoundaryState betaChi ν) (hi : 5 ≤ i)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (n : Normal) (k : ℤ)
    (hl : (Charge.latticeFold n k).Lattice) (hv : (Charge.latticeFold n k).commonSide 0 v)
    (hx : (D:ℝ) ≤ 8*‖v‖) (hy : (D:ℝ) ≤ 8*‖n.mirror k (-y)‖) :
    fourPoint ν 0 0 (n.mirror k v) (-y) ≤ fourPoint ν 0 0 v (-y) + loss ν ρ i D := by
  have he := Charge.mirrorSum_le (Charge.latticeFold n k) hl betaChi_pos.le hν
    (k := 2) (m := 1) (.inr rfl) (.inl rfl) hv none (some (-y))
  rw [mirrorSum_origin,mirrorSum_origin] at he
  change 2 * (fourPoint ν 0 0 (n.mirror k v) (-y) +
    fourPoint ν 0 0 (n.mirror k v) (n.mirror k (-y))) ≤
    2 * (fourPoint ν 0 0 v (-y) + fourPoint ν 0 0 v (n.mirror k (-y))) at he
  have hn : 0 ≤ fourPoint ν 0 0 (n.mirror k v) (n.mirror k (-y)) := by
    rw [free_unique hν free_at_chi]
    exact fourPoint_nonneg betaChi_pos.le _ _ _ _
  have hp := width_pos hν ρ i
  have ht : fourPoint ν 0 0 v (n.mirror k (-y)) ≤ loss ν ρ i D := by
    refine (local_estimate hν hi (by linarith [norm_nonneg v]) (by linarith [norm_nonneg (n.mirror k (-y))])
      ρ).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (point_near hν hD hx)
      (point_near hν hD hy)) (by positivity)).trans_eq (by unfold loss; ring)
  linarith only [he,hn,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
