module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Kernel

/-! Different subsequences may have different sphere vectors or
different spectral resolutions. The two four-point patterns recover
one and the same singlet integral, which determines the thermal
dimension for every leading line visible in the dipole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory Crossing Crossing.Mobius
open scoped Topology

variable {Q : FieldLaw 2} {Δ Δ' e e' : ℝ} {μ μ' : Spectrum}
    {L L' : Line Q}

theorem Radial.singlet_eq (d : Radial Q Δ μ) (d' : Radial Q Δ' μ') {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    (∫ x, r ^ x.1 ∂μ .singlet) = ∫ x, r ^ x.1 ∂μ' .singlet := by
  have hδ := d.dimension_unique d'
  subst Δ'
  have hi := interior_real hr hr'
  have he (s : Fin 4 → ℝ) :
      pattern (d.K 4) Δ s r = pattern (d'.K 4) Δ s r := by
    unfold pattern
    refine congrArg ((4 * ‖(r : ℂ)‖)^(2*Δ) * ·) (Finset.sum_congr rfl fun l _ => ?_)
    exact congrArg (polarization s l * ·) (d.kernel_eq d' l (point_injective.comp hi.frame_injective))
  have ha := he alternating
  have hb := he reversed
  rw [d.resolution.alternate r hi, d'.resolution.alternate r hi] at ha
  rw [d.resolution.reverse r hi, d'.resolution.reverse r hi] at hb
  have hz : Spectrum.value μ r .singlet = Spectrum.value μ' r .singlet := by
    linarith only [ha,hb]
  simpa only [Spectrum.value, partialWave_real hr, add_right_inj] using hz

/-- Compare a line dominating one resolution to a line seen in
another one, both on the same magnetic law. -/
theorem Radial.energy_le (d : Radial Q Δ μ) (d' : Radial Q Δ' μ')
    (hd : L.Dimension e) (hd' : L'.Dimension e')
    (hu : L.Dominates μ) (hl : L'.Visible μ') : e ≤ e' := by
  obtain ⟨C,hC⟩ := hu
  obtain ⟨c,hc,hc'⟩ := hl
  suffices hh : ∀ᵐ x ∂Measure.dirac (e',(0 : ℕ)), e ≤ x.1 by simpa using hh
  apply threshold_of_power (C := C/c)
  filter_upwards [hC,hc',self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r h₁ h₂ h₃ h₄
  rw [hd.radial h₃ h₄.le,d.singlet_eq d' h₃ h₄] at h₁
  rw [hd'.radial h₃ h₄.le] at h₂
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac, div_mul_eq_mul_div, le_div_iff₀' hc]
  exact h₂.trans h₁

theorem Radial.energy_unique (d : Radial Q Δ μ) (d' : Radial Q Δ' μ')
    (hd : L.Dimension e) (hd' : L'.Dimension e')
    (hu : L.Dominates μ) (hl : L.Visible μ) (hu' : L'.Dominates μ') (hl' : L'.Visible μ') :
    e = e' :=
  le_antisymm (d.energy_le d' hd hd' hu hl') (d'.energy_le d hd' hd hu' hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
