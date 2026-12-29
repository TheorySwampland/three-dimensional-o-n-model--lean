module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Induction
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Extension of the odd bound to observables with a finite sixth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Filter
open scoped Topology ENNReal

theorem Control.extend {A q : ℝ} (hc : Control β ν A q r s)
    (hν : Row β ν) (hX : InBox ν r X) (hi : Invariant X)
    (ho : ∀ σ, X (σ ∘ Neg.neg) = -X σ) (h₆ : MemLp X 6 (freeCube β (2*r)).toMeasure) :
    mirror ν X s ≤ bound A q r s (eLpNorm X 6 (freeCube β (2*r)).toMeasure).toReal := by
  let M := (eLpNorm X 6 (freeCube β (2*r)).toMeasure).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have ht : Tendsto (fun L => bound A q r s L) (𝓝[>] M) (𝓝 (bound A q r s M)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hh : M < L := hL
  apply le_of_tendsto (Detect.tendsto_mirror_cut hν hX.measurable hX.memLp s)
  exact Eventually.of_forall fun j =>
    hc _ L (cut_test hX hi ho j) (hM.trans_lt hh)
      ((cut_sixth hX.measurable h₆ j).trans (pow_le_pow_left₀ hM hh.le 6))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end
