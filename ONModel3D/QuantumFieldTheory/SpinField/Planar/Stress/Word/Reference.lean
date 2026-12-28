module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Antipodal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection

/-!
# Reading the reference normalization from the reciprocal mesh

A single family of separated limits determines each measured factor's
limit. It suffices to test the two reference templates against their
respective antipodal pairs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {l : Part → ℝ}

/-- The three-point test for one cubic type at a single physical separation.
Its first slot is the fixed reference observable, evaluated with the replacement
constant. The other two slots are magnetic. -/
def ReferenceTest (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (G : ScalarStressKernel 2 (Fin 2))
    (D : Calibration) (l : Part → ℝ) (c : Part) : Prop :=
  let X := template Δ B z (D.base c) (polarization c)
  Tendsto (fun k =>
    let x := (k + 1) • ray c
    word ν Δ B z (constantNormalization D l) (integerMesh k) k
      ![.probe c X, .spin 0, .spin 0] ![0, x, -x]) atTop
      (𝓝 (G 3 ![.inr (polarization c), .inl 0, .inl 0] ![0, rayPoint c, -rayPoint c]))

theorem referenceTest_of_separated (hcal : Calibrated ν Δ B z D)
    (h : Separated ν Δ B z (constantNormalization D l) (correlations G) integerMesh)
    (c : Part) : ReferenceTest ν Δ B z G D l c := by
  obtain ⟨_, _, href⟩ := hcal
  have ht := tendsto_word_probe_ray h (admissible_template Δ B z (D.base c) c)
  have hu : (constantNormalization D l).coefficient c (template Δ B z (D.base c) (polarization c))
      = 1 := (href c).2.2.2.1
  rw [hu, one_mul] at ht
  exact ht

/-- A successful test forces the sign of the replacement constant.
In particular, zero is excluded before any division is cancelled. -/
theorem constant_of_referenceTest {D₀ : Calibration}
    (hcal : Calibrated ν Δ B z D)
    (h : Separated ν Δ B z D₀ (correlations G) integerMesh)
    (hm : ∀ (j : Fin 2 → Fin 2) (x : Config 2 2), Function.Injective x →
      G 2 (.inl ∘ j) x = K 2 j x) (hG : HasStressThreePoint G Δ)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) {c : Part} (htest : ReferenceTest ν Δ B z G D l c) :
    0 < l c ∧ Tendsto (D.factor c) atTop (𝓝 (l c)) := by
  obtain ⟨_, _, href⟩ := hcal
  obtain ⟨hp, he, _⟩ := href c
  have ht := tendsto_antipodal_div_factor_of_ray (D := constantNormalization D l)
    (X := template Δ B z (D.base c) (polarization c)) (c := c) (t := 1) h hm hG hK hd
    (by rw [one_mul]; exact htest)
  have hr : Tendsto (fun n => D.factor c n / l c) atTop (𝓝 1) := by
    refine ht.congr' ?_
    filter_upwards [he] with n hn
    rw [hn]
    rfl
  obtain ⟨n, hn⟩ := (hr.eventually_const_lt zero_lt_one).exists
  have hl := (div_pos_iff_of_pos_left (hp n)).mp hn
  refine ⟨hl, ?_⟩
  have ht' := hr.mul_const (l c)
  rw [one_mul] at ht'
  exact ht'.congr fun _ => div_mul_cancel₀ _ hl.ne'

/-- For the calibrated reference, a constant replacement that gets the separated
limits right must be positive and must equal the limit of the measured factor. -/
theorem constant_of_separated_reference
    (hcal : Calibrated ν Δ B z D)
    (h : Separated ν Δ B z (constantNormalization D l) (correlations G) integerMesh)
    (hm : ∀ (j : Fin 2 → Fin 2) (x : Config 2 2), Function.Injective x →
      G 2 (.inl ∘ j) x = K 2 j x) (hG : HasStressThreePoint G Δ)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) (c : Part) :
    0 < l c ∧ Tendsto (D.factor c) atTop (𝓝 (l c)) :=
  constant_of_referenceTest hcal h hm hG hK hd (referenceTest_of_separated hcal h c)

/-- Under the given two-point normalization, the separated and contact limits
already force both measured convergences in the frozen statement. -/
theorem IsLatticeStressTensor.constant_iff_limits
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) :
    HasConstantNormalization ν S z Δ B G T D l ↔
      HasLatticeLimits ν S z Δ B G T (constantNormalization D l) := by
  refine ⟨fun h' => h'.limits, fun h' => ?_⟩
  have hc := constant_of_separated_reference h.calibrated (h' _ integerMesh_vanishing).1
    (h.continuum.magnetization 2) h.continuum.threePoint hK hd
  exact ⟨fun c => (hc c).1, fun c => (hc c).2, h'⟩

/-- A fixed signed probe reads its unscaled three-point amplitude
in the same constants used for the lattice tensor. -/
theorem IsLatticeStressTensor.antipodal_probe_limit
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (h' : HasConstantNormalization ν S z Δ B G T D l)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) {c : Part} {X : Observable} (hX : Admissible c X) :
    Tendsto (antipodal ν Δ c X) atTop (𝓝 (l c * D.coefficient c X)) :=
  tendsto_antipodal_of_constant_separated (h'.limits _ integerMesh_vanishing).1
    (h.continuum.magnetization 2) h.continuum.threePoint hK hd hX (h'.positive c).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
