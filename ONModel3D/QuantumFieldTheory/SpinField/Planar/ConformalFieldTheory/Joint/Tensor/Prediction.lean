module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Elimination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! # Prediction of the calibrated tensor from a large cube

The two finite comparison estimates of the stress construction hold for
the magnetic limit itself, before any calibration is chosen. Hence the
prediction of the fixed tensor from a cube of radius q is at most a
constant times the inverse cube of q. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical NonGaussian Scaling MeasureTheory Filter
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress (Tensor)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Splitting (symmetricPart symmetricPart_symm)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Critical.Interaction.Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Stress.Insertion} {D : Calibration}
    {u : Part → ℝ}

/-- The inputs of all width comparisons, with no choice of base widths. -/
theorem template_estimates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : Stress.IsConformalStressTensor μ K Δ B G T) :
    ∃ ε C F : ℝ, 0 < ε ∧ (∀ c, FiniteComparison ν Δ c ε C) ∧
      (∀ c, TemplateStart ν Δ B z c ε F) := by
  have hB : B = shearValue K Δ :=
    tendsto_nhds_unique hG.shear (Stress.Shear.square_tendsto hν hS h)
  have ht := Current.bounded_twist
  have hb : shearValue K Δ ≠ 0 := hB ▸ hG.positive.ne'
  have hp := Equator.Window.Ramp.Shell.single_free hν
  have hc : MagneticComparison ν z K Δ :=
    ⟨Gap.Tower.Charge.closedAt hν hS h ht hb (Stress.Shear.square_tendsto hν hS h) hp,
      Gap.Visitor.visible hν hS h ht hp hb⟩
  obtain ⟨R, hR⟩ := hc.bounds hν hS h ht hb
  obtain ⟨E, _, hE⟩ := hR (fun _ => R) (fun _ => le_rfl)
  obtain ⟨ε, C, F, hε, hf, _, hs⟩ := hE.estimates
  exact ⟨ε, C, F, hε, hf, fun c => by rw [hB]; exact hs c⟩

/-- Tensor readings with the limiting constants have bounded predictions
from every positive physical radius. -/
theorem tensorPrediction_constant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hu : HasConstantNormalization ν S z Δ B G T D u)
    {a : ℕ → Spacing} (ha : Vanishing a) {w : Part → Width} (hw : ∀ c, Fits D a (w c)) :
    TensorPrediction Δ B z (constantNormalization D u) a w := by
  obtain ⟨ε, C, F, hε, hf, hs⟩ := template_estimates hν hS h hL.continuum
  have hP := hL.calibrated.tensorPrediction hε hf hs ha hw
  obtain ⟨_, _, hcal⟩ := hL.calibrated
  intro A hA p ρ hρ hp
  have hq (c : Part) : ∃ E : ℝ, 0 < E ∧ ∀ᶠ k in atTop,
      DependsOn (partRatio D u (a k) k c (w c) •
        readTensor Δ B z D (a k) k (Stress.Fixed.component A c) w) (box (p k) : Set Site) ∧
      prediction (partRatio D u (a k) k c (w c) •
        readTensor Δ B z D (a k) k (Stress.Fixed.component A c) w) (p k) ≤ E := by
    obtain ⟨E, hE, he⟩ := hP _ (component_symm hA c) p ρ hρ hp
    have hr := (tendsto_partRatio hu.positive hu.convergence ha c (hw c)).abs
    rw [abs_one] at hr
    refine ⟨2 * E, by positivity, ?_⟩
    filter_upwards [he, hr.eventually_le_const one_lt_two] with k hk hk'
    refine ⟨fun σ τ hστ => ?_, ?_⟩
    · simp only [Pi.smul_apply, hk.1 hστ]
    · rw [prediction_smul]
      exact mul_le_mul hk' hk.2 (prediction_nonneg _ _) zero_le_two
  obtain ⟨E, hE, he⟩ := hq .diagonal
  obtain ⟨H, hH, hh⟩ := hq .shear
  refine ⟨E + H, by positivity, ?_⟩
  filter_upwards [he, hh] with k hk hk'
  rw [readTensor_change fun c n => (hcal c).1 n]
  refine ⟨fun σ τ hστ => ?_, ?_⟩
  · simp only [Pi.add_apply, hk.1 hστ, hk'.1 hστ]
  · exact (prediction_add_le ((readTensor_bounded _ _ _ _ _ _ _ _).smul _)
      ((readTensor_bounded _ _ _ _ _ _ _ _).smul _) _).trans (add_le_add hk.2 hk'.2)

/-- One constant bounds the prediction of every entry from all large cubes. -/
theorem prediction_localTensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hu : HasConstantNormalization ν S z Δ B G T D u) :
    ∃ C : ℝ, ∃ q₀ : ℕ, ∀ i j : Fin 3, ∀ q : ℕ, q₀ ≤ q →
      (q : ℝ) ^ 3 * prediction (fun σ => localTensor Δ B z D u σ i j) q ≤ C := by
  have hP := tensorPrediction_constant hν hS h hL hu integerMesh_vanishing
    (w := fun _ => .reference) (fun _ => trivial)
  have hone (k : ℕ) : (integerMesh k).val * ((k + 1 : ℕ) : ℝ) = 1 := by
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero
    simp only [integerMesh, inverseWidth, Nat.succPNat_coe, Nat.succ_eq_add_one]
    exact inv_mul_cancel₀ hk
  have he (i j : Fin 3) : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ) ^ 3 *
      prediction (fun σ => localTensor Δ B z D u σ i j) (k + 1) ≤ C := by
    have hs := symmetricPart_symm (Matrix.single i j (1 : ℝ))
    obtain ⟨C, _, hC⟩ := hP _ hs (fun k => k + 1) 1 one_pos
      (tendsto_const_nhds.congr fun k => (hone k).symm)
    refine ⟨C, hC.mono fun k hk => ?_⟩
    have hr : readTensor Δ B z (constantNormalization D u) (integerMesh k) k
        (symmetricPart (Matrix.single i j 1)) (fun _ => .reference) =
        (((k + 1 : ℕ) : ℝ) ^ 3) • (fun σ => localTensor Δ B z D u σ i j) := by
      rw [← tensorValue_zero Δ B z D u (integerMesh k) k hs]
      funext σ
      have hz : (fun x => σ (0 + x)) = σ := funext fun x => congrArg σ (zero_add x)
      change (integerMesh k).val⁻¹ ^ 3 * contraction (symmetricPart (Matrix.single i j 1))
        (localTensor Δ B z D u (fun x => σ (0 + x))) = _ * _
      rw [hz, contraction_symmetricPart _ _ (localTensor_symm Δ B z D u σ), contraction_single,
        eq_inv_of_mul_eq_one_left (hone k), inv_inv]
    have hb := hk.2
    rwa [hr, prediction_smul, abs_of_nonneg (by positivity)] at hb
  choose C hC using he
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_all.mpr fun i => eventually_all.mpr fun j => hC i j)
  refine ⟨∑ i, ∑ j, |C i j|, N + 1, fun i j q hq => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  refine (hN k (by omega) i j).trans ((le_abs_self _).trans ?_)
  exact (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
