module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Variation
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! The lattice Ward pairing in physical space. For a traceless cubic
observable the two measured components sum to the original tensor contraction
with the strain, including the cell volume at the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open ContactGrid
open scoped Topology
open NonGaussian


/-- A family of microscopic tensors, indexed by the reciprocal mesh. -/
abbrev Microscopic := ℕ → SpinConfiguration 2 → Tensor

def projection (Q : Microscopic) (p : Part) (n : ℕ) : Observable :=
  fun σ => contraction (polarization p) (Q n σ)

/-- Direct contraction at the center, before any cubic projection. -/
def physical (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (Q : Microscopic) (n : ℕ) (u : Test) : ℝ :=
  let b := mesh n
  ∑' x : Site, b.val ^ 3 * ∫ σ, contraction (strain (velocity u.stream) (position b x))
    (Q n (QFTInfra.Lattice.MaximalCorrelation.translate x σ)) * magnetic S z b u σ ∂ν.toMeasure

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {Q : Microscopic} {n : ℕ} {X : Observable}

theorem magnetic_bounded (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing) (u : Test) :
    IsBoundedObservable (magnetic S z b u) :=
  .of_continuous (continuous_finsetProd _ fun i _ =>
    continuous_const.mul (continuous_raw_compact hS b (u.compact_magnetic i)))

theorem physical_integrable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hX : Integrable X ν.toMeasure) (z : Spacing → Spacing) (b : Spacing) (u : Test)
    (p : Part) (A : Tensor) (x : Site) :
    Integrable (fun σ => orbitSum A p X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) *
      magnetic S z b u σ) ν.toMeasure := by
  have h := (Threshold.reflected hν).1
  obtain ⟨hm, C, hC⟩ := magnetic_bounded hS z b u
  refine Integrable.mul_bdd ?_ hm.aestronglyMeasurable
    (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC σ))
  simp only [orbitSum]
  refine integrable_finsetSum _ fun k _ => ?_
  have hp := (h.cubic (facePermutation k) (direction ∘ fun _ => true)
    (fun _ => Or.inl rfl)).comp (h.stationary x)
  exact (hp.integrable_comp_of_integrable hX).const_mul _

theorem projected_add (hc : CubicTensor (Q n)) (ht : ∀ σ, (Q n σ).trace = 0)
    (u : Test) (y : Point 2) (σ : SpinConfiguration 2) :
    orbitSum (u.window .diagonal y) .diagonal (projection Q .diagonal n) σ +
      orbitSum (u.window .shear y) .shear (projection Q .shear n) σ =
        contraction (strain (velocity u.stream) y) (Q n σ) := by
  have hs (p : Part) :
      orbitSum (u.window p y) p (projection Q p n) σ = contraction (u.window p y) (Q n σ) := by
    unfold projection
    rw [hc.orbitSum ht _ ((u.isWindow p).2.1 _)]
    simp only [Test.window, component_same]
  rw [hs, hs, ← u.add_window]
  simp only [contraction, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem latticeReading_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hc : CubicTensor (Q n)) (ht : ∀ σ, (Q n σ).trace = 0)
    (hi : ∀ p, Integrable (projection Q p n) ν.toMeasure)
    (z : Spacing → Spacing) (u : Test) :
    latticeReading ν z (projection Q) n u = physical ν S z Q n u := by
  rw [latticeReading, measured_eq_tsum hν hS (hi .diagonal),
    measured_eq_tsum hν hS (hi .shear), ← (summable_site _ _ _ _ _ _ _).tsum_add
      (summable_site _ _ _ _ _ _ _), physical]
  refine tsum_congr fun x => ?_
  have h (p : Part) := physical_integrable hν hS (hi p) z (mesh n) u p
    (u.window p (position (mesh n) x)) x
  rw [site, site, ← mul_add, ← integral_add (h .diagonal) (h .shear)]
  refine congrArg (_ * ·) (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  dsimp only
  rw [← add_mul, projected_add hc ht]

/-- For a symmetric tensor the full velocity gradient gives exactly the
same response as its symmetric part. -/
theorem contraction_strain (v : Fin 3 → RealTest) (y : Point 2)
    {A : Tensor} (ha : A.IsSymm) :
    contraction (strain v y) A =
      ∑ i, ∑ j, fderiv ℝ (v j) y (Pi.single i 1) * A i j := by
  simp only [contraction, strain, Matrix.of_apply, div_mul_eq_mul_div, add_mul,
    ← Finset.sum_div, Finset.sum_add_distrib]
  have he : (∑ i, ∑ j, fderiv ℝ (v i) y (Pi.single j 1) * A i j) =
      ∑ i, ∑ j, fderiv ℝ (v j) y (Pi.single i 1) * A i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha.apply i j]
  rw [he]
  ring

/-- The microscopic error has the translated magnetic product on its
right-hand side. No continuum quantity or unknown scaling coefficient occurs. -/
def MicroscopicWard (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (Q : Microscopic) : Prop :=
  ∀ u, Tendsto (fun n => physical ν S z Q n u - variation ν S z n u) atTop (𝓝 0)

theorem MicroscopicWard.of_bound {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (he : ∀ u, ∃ C ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      |physical ν S z Q n u - variation ν S z n u| ≤ C * h n ^ ε) :
    MicroscopicWard ν S z Q := by
  intro u
  obtain ⟨C, ε, hε, hu⟩ := he u
  have ht := (hh.rpow_const (Or.inr hε.le)).const_mul C
  rw [Real.zero_rpow hε.ne', mul_zero] at ht
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hu) ht

theorem MicroscopicWard.trueWard {μ : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)}
    {T : Insertion} {Δ B : ℝ} (hw : MicroscopicWard ν S z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ)
    (hi : IsStressInsertion G Δ B T) (ht : Ward μ Δ T)
    (hc : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0)
    (hX : ∀ p, ∀ᶠ n in atTop, IntegrableProbe p (projection Q p n)) :
    TrueWard μ Δ (latticeReading ν z (projection Q)) := by
  apply trueWard_of_variation hS hl hi ht
  intro u
  apply (hw u).congr'
  filter_upwards [hc, hX .diagonal, hX .shear] with n hn hd hf
  have hJ (p : Part) : Integrable (projection Q p n) ν.toMeasure := by
    cases p
    · exact hd.integrable_state hν
    · exact hf.integrable_state hν
  rw [latticeReading_eq hν hS hn.1 hn.2 hJ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
