module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Scale

/-!
# A normalization criterion in terms of the unscaled lattice spins

A sufficiently wide but fixed face tensor has a nonzero leading coefficient.
Its transverse square differs from the normalized stencil's square by a
positive constant. Testing arbitrarily large fixed radii removes the dependence
of the criterion on the chosen cutoff, the magnetic units and the limiting field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.CFT
open QFTInfra.Lattice.MaximalCorrelation (translate)
open scoped Topology

/-- The signed contraction with the unscaled six-pair tensor at one fixed radius. -/
def faceProbe (c : Part) (R : ℕ+) : Observable :=
  fun σ => contraction (polarization c) (Face.tensor R.val σ)

/-- A strictly positive finite transverse two-point amplitude. -/
def HasPositiveSquare (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) : Prop :=
  ∃ v : ℝ, 0 < v ∧ Tendsto (transversePair ν X X) atTop (𝓝 v)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {l : Part → ℝ}
    {c : Part} {R : ℕ+} {X : Observable}

theorem transverse_square_smul (ν : ProbabilityMeasure (SpinConfiguration 2))
    (X : Observable) (a : ℝ) (n : ℕ) :
    transversePair ν (a • X) (a • X) n = a ^ 2 * transversePair ν X X n := by
  rw [transversePair, transversePair, mul_left_comm (a ^ 2), ← integral_const_mul (a ^ 2)]
  refine congrArg ((n : ℝ) ^ 6 * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, pow_two]
  exact mul_mul_mul_comm _ _ _ _

theorem HasPositiveSquare.smul (h : HasPositiveSquare ν X) {a : ℝ} (ha : a ≠ 0) :
    HasPositiveSquare ν (a • X) := by
  obtain ⟨v, hv, ht⟩ := h
  exact ⟨_, mul_pos (sq_pos_of_ne_zero ha) hv,
    (ht.const_mul (a ^ 2)).congr fun n => (transverse_square_smul ν X a n).symm⟩

theorem positiveSquare_template_iff (hd : 0 < Δ) (hb : 0 < B) (z : Spacing → Spacing)
    (R : ℕ+) (c : Part) :
    HasPositiveSquare ν (template Δ B z R (polarization c)) ↔ HasPositiveSquare ν (faceProbe c R) := by
  rw [template_eq_face Δ B z R _ (polarization_symm c)]
  have hs := (templateScale_pos hd hb z R).ne'
  refine ⟨fun h => ?_, fun h => h.smul hs⟩
  have ht := h.smul (inv_ne_zero hs)
  rw [inv_smul_smul₀ hs] at ht
  exact ht

/-- Only nonzero leading coefficient is required. This includes either sign. -/
theorem IsLatticeStressTensor.factor_limit_iff_positiveSquare
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hd : 0 < Δ)
    (hX : Admissible c X) (hc : D.coefficient c X ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ Tendsto (D.factor c) atTop (𝓝 r)) ↔ HasPositiveSquare ν X := by
  have hp := mul_pos (sq_pos_of_ne_zero hc) (transverse_amplitude_pos hd h.continuum.positive c)
  constructor
  · rintro ⟨r, hr, ht⟩
    have hs := tendsto_transverse_square_div_factor (h.limits _ integerMesh_vanishing).1 h.reads hX
    obtain ⟨_, _, href⟩ := h.calibrated
    refine ⟨_, mul_pos (sq_pos_of_pos hr) hp, ((ht.pow 2).mul hs).congr fun n => ?_⟩
    exact mul_div_cancel₀ _ (sq_pos_of_pos ((href c).1 n)).ne'
  · rintro ⟨v, hv, ht⟩
    exact ⟨_, Real.sqrt_pos.mpr (div_pos hv hp), h.factor_limit_of_probeSquare hd hX hc hv ht⟩

/-- The cutoff is shared by both cubic types in a fixed calibration. -/
theorem IsLatticeStressTensor.factor_limit_iff_faceSquare
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hd : 0 < Δ)
    (c : Part) (hR : D.cutoff ≤ R.val) :
    (∃ r : ℝ, 0 < r ∧ Tendsto (D.factor c) atTop (𝓝 r)) ↔
      HasPositiveSquare ν (faceProbe c R) := by
  obtain ⟨_, _, href⟩ := h.calibrated
  have hu := (href c).2.2.2.2.1 R hR
  exact (h.factor_limit_iff_positiveSquare hd (admissible_template Δ B z R c) hu.ne').trans
    (positiveSquare_template_iff hd h.continuum.positive z R c)

/-- Each type may use its own unbounded set of radii. At every selected radius
the transverse distance tends to infinity with that radius held fixed. -/
theorem IsLatticeStressTensor.exists_constant_iff_faceSquare
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S) (hd : 0 < Δ) :
    (∃ l, HasConstantNormalization ν S z Δ B G T D l) ↔
      ∀ c : Part, ∃ᶠ R : ℕ+ in atTop, HasPositiveSquare ν (faceProbe c R) := by
  have hcut : ∀ᶠ R : ℕ+ in atTop, D.cutoff ≤ R.val :=
    tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop D.cutoff)
  constructor
  · rintro ⟨l, hl⟩ c
    exact (hcut.mono fun _ hR => (h.factor_limit_iff_faceSquare hd c hR).mp
      ⟨l c, hl.positive c, hl.convergence c⟩).frequently
  · intro ht
    have hf (c : Part) : ∃ r : ℝ, 0 < r ∧ Tendsto (D.factor c) atTop (𝓝 r) := by
      obtain ⟨R, hR, hc⟩ := ((ht c).and_eventually hcut).exists
      exact (h.factor_limit_iff_faceSquare hd c hc).mpr hR
    choose l hp hw using hf
    exact ⟨l, h.constant_of_tendsto hS hp hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
