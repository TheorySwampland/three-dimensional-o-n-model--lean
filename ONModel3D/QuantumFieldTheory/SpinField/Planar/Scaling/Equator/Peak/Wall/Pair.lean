module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Summability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Cubic

/-! # The uncentered divergence two-point series

The normalization is the physical fourth power at each insertion.
Only the support after a finite number of terms is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error spacing)
open Set MeasureTheory Real
open Selection.Speed
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β γ ν ν₀ K C : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O L : Set Z} {m : Z → ℝ}


open Selection.Observation.Estimate.Discrete (vector)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Displacement (inBox_bounded)

/-- The two-insertion lattice condition uses just the free spin state.
The two insertions use the same physical scale, and have separation
exactly twice the integer physical radius. -/
theorem Table.pair_iff (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hν : 0 < ν)
    (i : Fin 3) (ht : ∀ s, T.X s = vector (spacing s) (V s) i) :
    Summable (fun j : ℕ => exp (j:ℝ)^8 *
      ∫ σ, Displacement.divergence (V j) i σ *
        Displacement.divergence (V j) i (σ ∘ axisReflection 2 (2 * terminal j)) ∂μ.toMeasure) ↔
      Envelope (exponential (signal V) t₀ ν) 1 := by
  rw [← h.mirror_sum_iff hμ hν]
  apply summable_congr_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually T.bounded,
    tendsto_natCast_atTop_atTop.eventually (T.localize _ one_pos)] with j hb hl
  rw [initial,one_mul,Nat.floor_natCast] at hl
  have hw := inBox_bounded μ hb hl
  rw [Shell.mirror_sq hμ hw.measurable hw.memLp hl le_rfl,ht]
  simp only [vector, spacing, exp_neg, inv_inv,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_mul_mul_comm (exp (j:ℝ)^4) _ (exp (j:ℝ)^4) _, ← sq,
    ← pow_mul]
  rw [integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
