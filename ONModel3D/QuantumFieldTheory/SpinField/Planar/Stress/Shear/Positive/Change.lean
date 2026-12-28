module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Partner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Ward

/-! The probe may move with the radius, provided only its magnetic
radial norm stays bounded. No common-center translation law or
normalization of the response is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open Fixed (polarization)
open Fixed.Construction.Response (Test Triple velocity velocity_trace magneticReading magnetic_detector)

variable {p q x y : Point 2} {r : ℝ}

/-- The two orientations of a shifted pair have the same even
component. Antipodal pairs are fixed by this operation. -/
def average (K : Kernel 2) (Δ : ℝ) (p q : Point 2) (h : ℝ) : Magnetic K Δ :=
  (1 / 2 : ℝ) • (scaled K Δ p q h + scaled K Δ (-q) (-p) h)

/-- Subtract pairs with the same separation before dividing by the
cube. Thus even a large scalar term does not enter the test. -/
def change (K : Kernel 2) (Δ : ℝ) (p q x y : Point 2) (h : ℝ) : Magnetic K Δ :=
  (h ^ 3)⁻¹ • (average K Δ p q h - average K Δ x y h)

theorem average_diameter (K : Kernel 2) (Δ : ℝ) (p : Point 2) (h : ℝ) :
    average K Δ p (-p) h = scaled K Δ p (-p) h := by
  rw [average, neg_neg, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀
    (show (2 : ℝ) ≠ 0 by norm_num), one_smul]

theorem change_center (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) :
    Tendsto (change K Δ p q (half p q) (-(half p q))) (𝓝[>] 0) (𝓝 0) := by
  have ht := (even_strong hν hS h hp hq hpq).const_smul (1 / 2 : ℝ)
  rw [smul_zero] at ht
  refine ht.congr fun t => ?_
  rw [change, average_diameter, average, even, smul_comm (1 / 2 : ℝ), smul_sub,
    smul_smul (1 / 2 : ℝ) 2, one_div, inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), one_smul]

theorem change_diameter (K : Kernel 2) (Δ : ℝ) (u v : Direction) (ht : 0 < h)
    (hr : 0 < r) :
    change K Δ (r • u.val) (-(r • u.val)) (r • v.val) (-(r • v.val)) h =
      (r ^ 3 / r ^ (2 * Δ)) • contrast K Δ u v (h * r) := by
  rw [change, average_diameter, average_diameter, scaled_diameter _ _ _ _ _ hr ht,
    scaled_diameter _ _ _ _ _ hr ht, ← smul_sub, contrast, smul_smul, smul_smul, mul_pow]
  congr 1
  field_simp

theorem change_zero (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0)) (hr : 0 < r)
    {u v : Direction} (ho : u.val ⬝ᵥ v.val = 0) :
    Tendsto (change K Δ (r • u.val) (-(r • u.val)) (r • v.val) (-(r • v.val)))
      (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝[>] 0) :=
    (UniqueCFT.tendsto_pos_mul_zero hr).congr fun _ => mul_comm _ _
  have ht := ((contrast_zero hc hb ho).comp hs).const_smul (r ^ 3 / r ^ (2 * Δ))
  rw [smul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (change_diameter K Δ u v ht hr).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
