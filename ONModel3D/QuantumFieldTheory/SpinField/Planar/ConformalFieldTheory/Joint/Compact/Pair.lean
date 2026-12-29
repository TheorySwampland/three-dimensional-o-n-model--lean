module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change

/-!
# Six magnetic pairs of variable width as tame insertions

At widths which shrink in physical units the six pairs are tame. Along
any two admissible choices of the widths, also different ones for the
two cubic types, they differ by a negligible insertion. This includes
the fixed local tensor and widths which diverge in lattice units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open Stress (Tensor)
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Critical.Interaction.Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Stress.Insertion} {D : Calibration}
    {u : Part → ℝ} {a : ℕ → Spacing} {w : Part → Width} {A : Tensor}
    {X : ℕ → Observable}

/-- A vanishing scalar makes every tame insertion negligible. -/
theorem Tame.vanishing_smul (hX : Tame a X) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Negligible a (fun k => t k • X k) := by
  refine Negligible.of_vanish (fun k => (hX.bounded k).smul _) ?_ fun ρ p hρ hp => ?_
  · obtain ⟨r, hr, hs⟩ := hX.support
    refine ⟨r, hr, fun k σ τ he => ?_⟩
    simp only [Pi.smul_apply, hs k he]
  obtain ⟨E, hE⟩ := hX.prediction ρ p hρ hp
  have h := ht.abs.mul_const E
  rw [abs_zero, zero_mul] at h
  refine squeeze_zero' (.of_forall fun _ => prediction_nonneg _ _) ?_ h
  filter_upwards [hE] with k hk
  rw [prediction_smul]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

/-- The readings with their measured or constant factors are tame. -/
theorem tame_template (hP : TensorPrediction Δ B z D a w) (ha : Vanishing a)
    (hw : ∀ c, Fits D a (w c)) (hA : A.IsSymm) :
    Tame a (fun k => readTensor Δ B z D (a k) k A w) where
  bounded k := readTensor_bounded Δ B z D (a k) k A w
  support := ⟨fun k => tensorRadius D k w, tendsto_tensorRadius ha hw,
    fun k => readTensor_dependsOn Δ B z D (a k) k A w⟩
  prediction ρ p hρ hp := by
    obtain ⟨E, _, hE⟩ := hP A hA p ρ hρ hp
    exact ⟨E, hE.mono fun _ hk => hk.2⟩

private theorem negligible_measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D) (ha : Vanishing a)
    (hw : ∀ c, Fits D a (w c)) (hA : A.IsSymm) :
    Tame a (fun k => readTensor Δ B z D (a k) k A w) ∧
      Negligible a (fun k => readTensor Δ B z D (a k) k A w -
        readTensor Δ B z D (a k) k A (fun _ => .reference)) := by
  obtain ⟨ε, C, F, hε, hf, hs⟩ := template_estimates hν hS h hL.continuum
  have hX := tame_template (hL.calibrated.tensorPrediction hε hf hs ha hw) ha hw hA
  have hr : ∀ c, Fits D a ((fun _ => .reference : Part → Width) c) := fun _ => trivial
  have hY := tame_template (hL.calibrated.tensorPrediction hε hf hs ha hr) ha hr hA
  exact ⟨hX, { hX.sub hY with
    vanish := fun ρ p hρ hp =>
      hL.calibrated.tendsto_readTensor_sub_reference hε hf hs ha hA hw hρ hp }⟩

/-- All admissible widths have the same insertion up to a negligible one,
also with the limiting constants in place of the measured factors. -/
theorem negligible_width (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hu : HasConstantNormalization ν S z Δ B G T D u) (ha : Vanishing a)
    (hw : ∀ c, Fits D a (w c)) (hA : A.IsSymm) :
    Negligible a (fun k => readTensor Δ B z (constantNormalization D u) (a k) k A w -
      readTensor Δ B z (constantNormalization D u) (a k) k A (fun _ => .reference)) := by
  obtain ⟨_, _, hc⟩ := id hL.calibrated
  have hr : ∀ c, Fits D a ((fun _ => .reference : Part → Width) c) := fun _ => trivial
  let X (v : Part → Width) (c : Part) (k : ℕ) := readTensor Δ B z D (a k) k
    (Stress.Fixed.component A c) v
  have ht (v : Part → Width) (hv : ∀ c, Fits D a (v c)) (c : Part) :
      Negligible a (fun k => (partRatio D u (a k) k c (v c) - 1) • X v c k) := by
    refine (negligible_measured hν hS h hL ha hv (component_symm hA c)).1.vanishing_smul ?_
    have hp := (tendsto_partRatio hu.positive hu.convergence ha c (hv c)).sub_const 1
    rwa [sub_self] at hp
  have hd (c : Part) : Negligible a (fun k => (partRatio D u (a k) k c (w c) - 1) • X w c k +
      (X w c k - X (fun _ => .reference) c k) + (-1 : ℝ) •
        ((partRatio D u (a k) k c .reference - 1) • X (fun _ => .reference) c k)) :=
    ((ht w hw c).add (negligible_measured hν hS h hL ha hw (component_symm hA c)).2).add
      ((ht _ hr c).smul (-1))
  refine Eq.mp (congrArg (Negligible a) (funext fun k => ?_)) ((hd .diagonal).add (hd .shear))
  rw [readTensor_change (fun c n => (hc c).1 n), readTensor_change (fun c n => (hc c).1 n)]
  funext σ
  simp only [X, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The insertion of the fixed local tensor is replaced by the six pairs
with any admissible widths. -/
theorem negligible_template (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hu : HasConstantNormalization ν S z Δ B G T D u) (ha : Vanishing a)
    (hA : A.IsSymm) {w : Part → Width} (hw : ∀ c, Fits D a (w c)) :
    Negligible a (fun k => readTensor Δ B z (constantNormalization D u) (a k) k A w -
      insertion z (localTensor Δ B z D u) (a k) (.inr A)) := by
  have he (k : ℕ) : insertion z (localTensor Δ B z D u) (a k) (.inr A) =
      readTensor Δ B z (constantNormalization D u) (a k) k A (fun _ => .reference) :=
    tensorValue_zero Δ B z D u (a k) k hA
  simp only [he]
  exact negligible_width hν hS h hL hu ha hw hA

/-- The fixed tensor satisfies the only additional input of the labels. -/
theorem tensorBound_localTensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hu : HasConstantNormalization ν S z Δ B G T D u) :
    TensorBound (localTensor Δ B z D u) := prediction_localTensor hν hS h hL hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
