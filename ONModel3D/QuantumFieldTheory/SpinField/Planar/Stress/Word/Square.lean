module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Test

/-!
# Fixed autocorrelation criterion for constant normalization

The two reference probes have leading coefficient one. Each transverse
autocorrelation divided by the square of its measured factor has a strictly
positive limit. This identifies both constants from the raw autocorrelations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.CFT
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {l : Part → ℝ}
    {c d : Part} {X Y : Observable}

/-- Transverse correlation of one reference stencil with itself. -/
def referenceSquare (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (c : Part) : ℕ → ℝ :=
  let U := template Δ B z (D.base c) (polarization c)
  transversePair ν U U

theorem transverse_amplitude_pos (hd : 0 < Δ) (hb : 0 < B) (c : Part) :
    0 < stressCoefficient Δ B * contraction (polarization c) (polarization c) := by
  rw [polarization_norm, stressCoefficient]
  cases c <;> norm_num <;> positivity

/-- The unscaled amplitudes of any two admissible probes determine their
transverse two-point limit. Both cubic types are allowed in the same word. -/
theorem IsLatticeStressTensor.transversePair_limit
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hn : HasConstantNormalization ν S z Δ B G T D l)
    (hX : Admissible c X) (hY : Admissible d Y) :
    Tendsto (transversePair ν X Y) atTop
      (𝓝 ((l c * D.coefficient c X) * (l d * D.coefficient d Y) *
        (stressCoefficient Δ B * contraction (polarization c) (polarization d)))) := by
  have ht := tendsto_transversePair_div_factor (hn.limits _ integerMesh_vanishing).1 h.reads hX hY
  have he : l c * D.coefficient c X * (l d * D.coefficient d Y) =
      l c * l d * (D.coefficient c X * D.coefficient d Y) := mul_mul_mul_comm _ _ _ _
  rw [he, mul_assoc (l c * l d)]
  exact (ht.const_mul (l c * l d)).congr fun _ =>
    mul_div_cancel₀ _ (mul_pos (hn.positive c) (hn.positive d)).ne'

/-- The transverse square has no residual component beyond its measured
magnetic amplitude in the constant normalization. -/
theorem IsLatticeStressTensor.transverse_defect_limit
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hn : HasConstantNormalization ν S z Δ B G T D l)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) (hX : Admissible c X) :
    Tendsto (fun n => transversePair ν X X n - antipodal ν Δ c X n ^ 2 *
      (stressCoefficient Δ B * contraction (polarization c) (polarization c)))
      atTop (𝓝 0) := by
  have hs := ((h.antipodal_probe_limit hn hK hd hX).pow 2).mul_const
    (stressCoefficient Δ B * contraction (polarization c) (polarization c))
  have ht := h.transversePair_limit hn hX hX
  rw [← pow_two] at ht
  simpa only [sub_self] using ht.sub hs

/-- This positive reference limit is already available in the measured calibration. -/
theorem IsLatticeStressTensor.referenceSquare_div_factor
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (c : Part) :
    Tendsto (fun n => referenceSquare ν Δ B z D c n / D.factor c n ^ 2) atTop
      (𝓝 (stressCoefficient Δ B * contraction (polarization c) (polarization c))) := by
  obtain ⟨_, _, href⟩ := h.calibrated
  have ht := tendsto_transverse_square_div_factor (h.limits _ integerMesh_vanishing).1 h.reads
    (admissible_template Δ B z (D.base c) c)
  rw [(href c).2.2.2.1, one_pow, one_mul] at ht
  exact ht

theorem IsLatticeStressTensor.referenceSquare_limit
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hn : HasConstantNormalization ν S z Δ B G T D l) (c : Part) :
    Tendsto (referenceSquare ν Δ B z D c) atTop
      (𝓝 (l c ^ 2 * (stressCoefficient Δ B * contraction (polarization c) (polarization c)))) := by
  obtain ⟨_, _, href⟩ := h.calibrated
  have hx := admissible_template Δ B z (D.base c) c
  have ht := h.transversePair_limit hn hx hx
  rw [(href c).2.2.2.1, mul_one, ← pow_two] at ht
  exact ht

/-- A probe with nonzero leading coefficient determines the measured factor.
The raw square need only be nonzero eventually, once it approaches a positive limit. -/
theorem IsLatticeStressTensor.factor_limit_of_probeSquare
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hd : 0 < Δ) (hX : Admissible c X) (hc : D.coefficient c X ≠ 0)
    {v : ℝ} (hv : 0 < v) (hr : Tendsto (transversePair ν X X) atTop (𝓝 v)) :
    Tendsto (D.factor c) atTop
      (𝓝 (Real.sqrt (v / (D.coefficient c X ^ 2 *
        (stressCoefficient Δ B * contraction (polarization c) (polarization c)))))) := by
  obtain ⟨_, _, href⟩ := h.calibrated
  have hp := mul_pos (sq_pos_of_ne_zero hc) (transverse_amplitude_pos hd h.continuum.positive c)
  have ht := tendsto_transverse_square_div_factor (h.limits _ integerMesh_vanishing).1 h.reads hX
  refine (hr.div ht hp.ne').sqrt.congr' ?_
  filter_upwards [hr.eventually_ne hv.ne'] with n hn
  change Real.sqrt (transversePair ν X X n / (transversePair ν X X n / D.factor c n ^ 2)) = _
  rw [div_div_cancel₀ hn, Real.sqrt_sq ((href c).1 n).le]

/-- For the reference probe the leading coefficient is exactly one. -/
theorem IsLatticeStressTensor.factor_limit_of_referenceSquare
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hd : 0 < Δ) {v : ℝ} (hv : 0 < v)
    (hr : Tendsto (referenceSquare ν Δ B z D c) atTop (𝓝 v)) :
    Tendsto (D.factor c) atTop
      (𝓝 (Real.sqrt (v / (stressCoefficient Δ B * contraction (polarization c) (polarization c))))) := by
  obtain ⟨_, _, href⟩ := h.calibrated
  have hu := (href c).2.2.2.1
  have ht := h.factor_limit_of_probeSquare hd (admissible_template Δ B z (D.base c) c)
    (hu.trans_ne one_ne_zero) hv hr
  rw [hu, one_pow, one_mul] at ht
  exact ht

/-- Both constants are determined separately by transverse autocorrelations.
The raw test uses no candidate normalization and leaves the stencil widths fixed. -/
theorem IsLatticeStressTensor.exists_constant_iff_referenceSquare
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S) (hd : 0 < Δ) :
    (∃ l, HasConstantNormalization ν S z Δ B G T D l) ↔
      ∀ c, ∃ v : ℝ, 0 < v ∧ Tendsto (referenceSquare ν Δ B z D c) atTop (𝓝 v) := by
  constructor
  · rintro ⟨l, hl⟩ c
    exact ⟨_, mul_pos (sq_pos_of_pos (hl.positive c))
      (transverse_amplitude_pos hd h.continuum.positive c), h.referenceSquare_limit hl c⟩
  · intro hr
    choose v hv ht using hr
    let l (c : Part) := Real.sqrt
      (v c / (stressCoefficient Δ B * contraction (polarization c) (polarization c)))
    have hp (c : Part) : 0 < l c := Real.sqrt_pos.mpr
      (div_pos (hv c) (transverse_amplitude_pos hd h.continuum.positive c))
    exact ⟨l, h.constant_of_tendsto hS hp
      (fun c => h.factor_limit_of_referenceSquare hd (hv c) (ht c))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
