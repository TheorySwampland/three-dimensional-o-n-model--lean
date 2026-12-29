module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.Positivity

/-! The calibrated component covariance supplies the Wick bound in unit
normalization. Undoing that normalization restores the original magnetic
kernel with its actual amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical Collision Filter MeasureTheory NonGaussian.Pairing
open Critical.Interaction (Reconstructs)
open QFTInfra.Foundation QFTInfra.WightmanAxiom Equator.Rigid
open FirstZero.Ball (RealWord word_limit exists_analytic)

variable {Q : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {Δ : ℝ}

private theorem component_smul {n : ℕ} (d : ℝ) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    RealWord (Q.map fun ω => d • ω) l f = RealWord Q l (fun i => d • f i) := by
  rw [RealWord, RealWord, mixedMoment_map_smul]
  simp only [mixedMoment, componentTest, map_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Fin.prod_const, integral_const_mul]

private theorem wordBound_smul (hw : WordBound Q) {d : ℝ} (hd : 0 ≤ d) :
    WordBound (Q.map fun ω => d • ω) where
  projection he f := by
    rw [mixedMoment_map_smul, mixedMoment_map_smul, hw.projection he f]
  comparison l f hf := by
    have he : axisKernel (Q.map fun ω => d • ω) f = axisKernel Q (fun i => d • f i) := by
      funext i j
      simpa only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, axisKernel] using! component_smul (Q := Q) d ![0,0] ![f i,f j]
    change 0 ≤ RealWord _ l f ∧ RealWord _ l f ≤ pairSum (sameColor l (axisKernel _ f)) Finset.univ
    rw [component_smul, he]
    exact hw.comparison l (f := fun i => d • f i) fun i x => mul_nonneg hd (hf i x)

/-- Uniform geometric Wick bound for every word with the indicated forward
Euclidean time gaps. -/
theorem wick_bound (hm : Reconstructs Q B W) (hu : Calibrated Q Δ) (ha : 0 < line Q 1)
    (hw : WordBound Q) (hd : 1/2 < Δ) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → (∀ i j, i < j → ((j.val - i.val : ℕ) : ℝ) * h ≤ x j 0 - x i 0) →
      |Equator.Magnetic.kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n := by
  let d : Spacing := ⟨(Real.sqrt (line Q 1))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr ha)⟩
  let P := Q.map fun ω => d.val • ω
  have hP := reconstructs_smul hm d
  obtain ⟨K,hK,_⟩ := exists_analytic hm
  obtain ⟨J,hJ,_⟩ := exists_analytic hP
  have hProbe := Equator.Magnetic.represents hm.1 hK
  have hNorm := Equator.Magnetic.represents hP.1 hJ
  have hBound := wordBound_smul hw d.property.le
  have hAxis (f g : RealTest) :
      (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂P.toMeasure) =
        ∫ x : Point 2 × Point 2, powerKernel Δ x.1 x.2 * f x.1 * g x.2 := by
    simpa only [P, d, ite_true, powerKernel] using! (hu 0 0 f g).2.2
  obtain ⟨C,hC,hW⟩ := Wick.power_bound hd
  refine ⟨d.val⁻¹ * C, mul_pos (inv_pos.mpr d.property) hC, fun n l x h hh hx => ?_⟩
  have hi := Wick.injective hh hx
  have he : Equator.Magnetic.kernel P n l x = d.val ^ n * Equator.Magnetic.kernel Q n l x := by
    have h₁ := word_limit hP.1 hNorm l hi Rotation.radius_tendsto (Rotation.probes_bump x)
    have h₂ := (word_limit hm.1 hProbe l hi Rotation.radius_tendsto
      (Rotation.probes_bump x)).const_mul (d.val ^ n)
    apply tendsto_nhds_unique h₁
    refine h₂.congr fun j => ?_
    simp only [RealWord, mixedMoment_map_smul]
  have hn := Compact.kernel_nonneg hm.1 hProbe hw l x hi
  have hb := (Compact.kernel_le hP.1 hNorm hBound hAxis l x hi).trans (hW n l x h hh hx)
  rw [he] at hb
  rw [abs_of_nonneg hn, mul_assoc, mul_pow, inv_pow]
  calc
    _ = (d.val ^ n)⁻¹ * (d.val ^ n * Equator.Magnetic.kernel Q n l x) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos d.property n)), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (pow_nonneg d.property.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
