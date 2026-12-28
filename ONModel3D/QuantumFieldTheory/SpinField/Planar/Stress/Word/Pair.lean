module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.TwoPoint

/-!
# Transverse two-point measurements on the reciprocal mesh

Each fixed observable carries its own factor. Reflection in the third
coordinate fixes both prescribed polarizations, leaving their ordinary
Euclidean contraction in the limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.CFT
open QFTInfra.Foundation hiding radius
open QFTInfra.Lattice.MaximalCorrelation (translate)
open scoped Topology

/-- The two probes are separated by n steps in the third coordinate. -/
def transversePair (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Observable) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 6 * ∫ σ, X σ * Y (translate (n • Pi.single 2 1) σ) ∂ν.toMeasure

theorem position_transverse (R : ℕ+) :
    position (inverseWidth R) (R.val • Pi.single 2 1) = axis (d := 2) 2 := by
  rw [position_inverseWidth]
  funext i
  simp [axis, Pi.single_apply]

theorem radius_transverse : radius (axis (d := 2) 2) = 1 := by
  norm_num [radius, axis, Pi.single_apply, Fin.sum_univ_three]

theorem transverse_ne_zero : axis (d := 2) 2 ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp [axis] at h2

theorem reflectedPair_transverse (A : Tensor) (d : Part) :
    reflectedPair (axis (d := 2) 2) A (polarization d) = contraction A (polarization d) := by
  have he : reflection (axis (d := 2) 2) * polarization d *
      (reflection (axis (d := 2) 2)).transpose = polarization d := by
    ext i j
    simp only [reflection, radius_transverse]
    cases d <;> fin_cases i <;> fin_cases j <;>
      norm_num [polarization, axis, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
        Matrix.vecMulVec_apply, Pi.single_apply]
  exact congrArg (contraction A) he

/-- The two negative multipliers cancel, with the exact sixth power of the inverse mesh. -/
theorem word_transversePair (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (R : ℕ+) (k : ℕ)
    (c d : Part) (X Y : Observable) :
    word ν Δ B z D (inverseWidth R) k ![.probe c X, .probe d Y] ![0, R.val • Pi.single 2 1] =
      transversePair ν X Y R.val / (D.factor c R.val * D.factor d R.val) := by
  have hz (σ : SpinConfiguration 2) : translate 0 σ = σ := by
    funext i
    simp [translate]
  rw [word, transversePair, mul_div_right_comm, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by
    simp only [Fin.prod_univ_two]
    change multiplier D (inverseWidth R) c * X (translate 0 σ) *
      (multiplier D (inverseWidth R) d * Y (translate (R.val • Pi.single 2 1) σ)) =
        (R.val : ℝ) ^ 6 / (D.factor c R.val * D.factor d R.val) *
          (X σ * Y (translate (R.val • Pi.single 2 1) σ))
    rw [hz, multiplier, multiplier, resolution_inverseWidth]
    simp only [inverseWidth, inv_inv, div_eq_mul_inv, mul_inv]
    ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {C : Correlations} {μ : FieldLaw 2} {P : Four}
    {c d : Part} {X Y : Observable}

/-- At transverse separation the two factor-normalized probes tend to the two-point
amplitude times their leading coefficients and the polarization contraction. -/
theorem tendsto_transversePair_div_factor
    (h : Separated ν Δ B z D C integerMesh) (hC : Reads μ Δ B P C)
    (hX : Admissible c X) (hY : Admissible d Y) :
    Tendsto (fun n => transversePair ν X Y n / (D.factor c n * D.factor d n)) atTop
      (𝓝 ((D.coefficient c X * D.coefficient d Y) *
        (stressCoefficient Δ B * contraction (polarization c) (polarization d)))) := by
  have hs : ∀ i, Allowed D integerMesh (![Slot.probe c X, .probe d Y] i) := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  have hx (k : ℕ) : position (integerMesh k) ∘ ![0, (k + 1) • Pi.single 2 1] =
      ![0, axis (d := 2) 2] := by
    funext i
    fin_cases i
    · change position (integerMesh k) 0 = 0
      funext j
      simp [position]
    · exact position_transverse k.succPNat
  have ht := tendsto_word_fixed h hs (fun k => ![0, (k + 1) • Pi.single 2 1])
    _ (Geometry.injective_two transverse_ne_zero.symm) hx
  have hl : label ∘ ![Slot.probe c X, .probe d Y] =
      ![Label.tensor (polarization c), Label.tensor (polarization d)] := by
    funext i
    fin_cases i <;> rfl
  have htwo := hC.2.2.2 _ transverse_ne_zero _ _ (polarization_symm c) (polarization_trace c)
    (polarization_symm d) (polarization_trace d)
  rw [hl, htwo, radius_transverse, one_pow, div_one, reflectedPair_transverse,
    Fin.prod_univ_two] at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact ht.congr fun k => word_transversePair ν Δ B z D k.succPNat k c d X Y

/-- Normalized autocorrelation of one admissible probe. -/
theorem tendsto_transverse_square_div_factor
    (h : Separated ν Δ B z D C integerMesh) (hC : Reads μ Δ B P C)
    (hX : Admissible c X) :
    Tendsto (fun n => transversePair ν X X n / D.factor c n ^ 2) atTop
      (𝓝 (D.coefficient c X ^ 2 *
        (stressCoefficient Δ B * contraction (polarization c) (polarization c)))) := by
  simpa only [pow_two] using tendsto_transversePair_div_factor h hC hX hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
