module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spectrum

/-! Choose a common loss after comparing the gap of the dipole
expansions, the spectral gap of the moving band and the numerical
margin from four-point crossing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter

variable {P : FieldLaw 2} {G : ℝ → ℝ} {E : FieldLaw 2 → ℝ} {H A : Dipole}
  {L : ℕ → Row} {α δ e : ℝ}

theorem Spectrum.mono (h : Spectrum P G E H A α) (hd : δ ≤ α) :
    Spectrum P G E H A δ := by
  obtain ⟨c, hc, D, hh⟩ := h
  refine ⟨c, hc, D, fun Y hY Δ hΔ => ?_⟩
  obtain ⟨x, y, hx, hy, μ, f, hi, hm, hs, he⟩ := hh _ hY Δ hΔ
  exact ⟨x, y, hx, hy, μ, f, hi, hm, hs.mono fun a ha => by linarith only [hd, ha], he⟩

private noncomputable def narrow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Band V e α) (hd : δ ≤ α) : Band V e δ where
  singlet := B.singlet
  coefficient := B.coefficient
  dilate := B.dilate
  test := B.test
  positive := B.positive
  eigen := B.eigen
  gap j x := (B.gap j x).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      (by linarith only [hd])) (norm_nonneg _))

/-- Lowering the loss reduces the set of moving rows that must be
tested. The magnetic coordinates and their exterior records are
unchanged. -/
theorem Reconstruction.mono (h : Reconstruction L P G E H A α) (hd : δ ≤ α) :
    Reconstruction L P G E H A δ := by
  intro Q hQ Δ hΔ r S z hS hl hr hs hz
  obtain ⟨good, hg, ht⟩ := h Q hQ Δ hΔ r S z hS hl hr hs hz
  refine ⟨good, hg, fun v hv hv' hb => ?_⟩
  obtain ⟨φ, hφ, he, V, hV, hV', B, w, hw, hx, h₁, h₂⟩ :=
    ht v hv hv' fun j b hj => hb j b
      ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
        (add_le_add_right hd (E Q))).trans_lt hj)
  exact ⟨φ, hφ, he, V, hV, hV', narrow B hd, w, hw, hx, h₁, h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
