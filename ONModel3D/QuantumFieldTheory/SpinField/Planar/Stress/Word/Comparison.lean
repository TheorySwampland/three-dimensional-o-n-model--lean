module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Face

/-!
# Comparing measured factors on a common spin law

Any two lattice realizations can use the same bare face probe at one radius
above both cutoffs. Its transverse square determines the limiting ratio of
their measured factors, even before either factor has a limit.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.CFT
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S S' : LatticeFamily}
    {Δ Δ' B B' : ℝ} {z z' : Spacing → Spacing} {μ μ' : FieldLaw 2} {K K' : Kernel 2}
    {D D' : Calibration} {G G' : ScalarStressKernel 2 (Fin 2)} {T T' : Insertion}

/-- The bare square of a fixed wide probe has positive asymptotic amplitude
after division by the measured normalization squared. -/
theorem IsLatticeStressTensor.exists_faceSquare_div_factor
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hd : 0 < Δ)
    (c : Part) {R : ℕ+} (hR : D.cutoff ≤ R.val) :
    ∃ v : ℝ, 0 < v ∧ Tendsto (fun n =>
      transversePair ν (faceProbe c R) (faceProbe c R) n / D.factor c n ^ 2) atTop (𝓝 v) := by
  obtain ⟨_, _, href⟩ := h.calibrated
  have hp := mul_pos (sq_pos_of_pos ((href c).2.2.2.2.1 R hR))
    (transverse_amplitude_pos hd h.continuum.positive c)
  have hs := sq_pos_of_pos (templateScale_pos hd h.continuum.positive z R)
  have ht := tendsto_transverse_square_div_factor (h.limits _ integerMesh_vanishing).1 h.reads
    (admissible_template Δ B z R c)
  refine ⟨_, div_pos hp hs, (ht.div_const (templateScale Δ B z R ^ 2)).congr fun n => ?_⟩
  rw [template_eq_face Δ B z R _ (polarization_symm c), transverse_square_smul,
    div_right_comm, mul_div_cancel_left₀ _ hs.ne']
  rfl

/-- A common law suffices. The reference radii, magnetic units and continuum
witnesses are allowed to differ. The limit is finite and strictly positive. -/
theorem IsLatticeStressTensor.exists_factor_ratio_of_same_state
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (h' : IsLatticeStressTensor ν S' z' μ' K' Δ' B' G' T' D')
    (hd : 0 < Δ) (hd' : 0 < Δ') (c : Part) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => D.factor c n / D'.factor c n) atTop (𝓝 r) := by
  let R := (max D.cutoff D'.cutoff).succPNat
  have hR : D.cutoff ≤ R.val := Nat.le_succ_of_le (le_max_left _ _)
  have hR' : D'.cutoff ≤ R.val := Nat.le_succ_of_le (le_max_right _ _)
  obtain ⟨v, hv, ht⟩ := h.exists_faceSquare_div_factor hd c hR
  obtain ⟨v', hv', ht'⟩ := h'.exists_faceSquare_div_factor hd' c hR'
  obtain ⟨_, _, hw⟩ := h.calibrated
  obtain ⟨_, _, hw'⟩ := h'.calibrated
  refine ⟨_, Real.sqrt_pos.mpr (div_pos hv' hv), (ht'.div ht hv.ne').sqrt.congr' ?_⟩
  filter_upwards [ht.eventually_ne hv.ne'] with n hn
  have hx := (div_ne_zero_iff.mp hn).1
  let x := transversePair ν (faceProbe c R) (faceProbe c R) n
  change Real.sqrt ((x / D'.factor c n ^ 2) / (x / D.factor c n ^ 2)) = _
  rw [div_div_div_cancel_left₀ _ _ hx, ← div_pow,
    Real.sqrt_sq (div_pos ((hw c).1 n) ((hw' c).1 n)).le]

/-- Solvability of the constant replacement on one lattice realization
transfers to any other on the same law. The numerical constants may change. -/
theorem IsLatticeStressTensor.exists_constant_iff_of_same_state
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (h' : IsLatticeStressTensor ν S' z' μ' K' Δ' B' G' T' D')
    (hS : IsRawField S) (hS' : IsRawField S') (hd : 0 < Δ) (hd' : 0 < Δ') :
    (∃ l, HasConstantNormalization ν S z Δ B G T D l) ↔
      ∃ l', HasConstantNormalization ν S' z' Δ' B' G' T' D' l' :=
  (h.exists_constant_iff_faceSquare hS hd).trans (h'.exists_constant_iff_faceSquare hS' hd').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
