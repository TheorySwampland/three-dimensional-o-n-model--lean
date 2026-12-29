module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Carry

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gate

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open UniqueCFT.Entropy
open Scaling.Equator.Plane (data)
open Bits

variable {x y : Row s} (B : Gate x y) {a b : Row (s ∪ t)}

/-- The outside record is unchanged. This also holds for further
digits at the very sites where the rotations are performed. -/
theorem mass (hν : IsFreeBoundaryState betaChi ν)
    (hd : Disjoint s t) (h : alignedRows x y a b) {u : Finset Bit}
    (hu : Disjoint (s ∪ t) u) (z : Row u) :
    ν.toMeasure.real (hit b ∩ hit z) =
      ∫ σ in hit a ∩ hit z, pair B.factor σ ∂ν.toMeasure := by
  have ha := (measurable_hit a).inter (measurable_hit z)
  have hb := (measurable_hit b).inter (measurable_hit z)
  have he := B.tilt hν (show Measurable ((hit b ∩ hit z).indicator (fun _ => (1:ℂ))) from measurable_const.indicator hb)
  rw [integral_indicator hb,setIntegral_const,Complex.real_smul,mul_one] at he
  apply Complex.ofReal_injective
  rw [← he,← integral_complex_ofReal,← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards with σ
  by_cases hσ : σ ∈ hit a ∩ hit z
  · rw [indicator_of_mem ((B.carries_joint hd h hu z σ).mpr hσ),mul_one,indicator_of_mem hσ]
  rw [indicator_of_notMem (mt (B.carries_joint hd h hu z σ).mp hσ),mul_zero,
    indicator_of_notMem hσ]

/-- The entry for any finer finite record is given by the original
one-sided weight, without new rotations on the extra digits. -/
theorem local_entry (hν : IsFreeBoundaryState betaChi ν)
    (hd : Disjoint s t) (h : alignedRows x y a b) :
    localState (data ν) (s ∪ t) a b = ∫ σ in hit a, B.factor σ ∂ν.toMeasure := by
  obtain ⟨p,hp,hp'⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Bit)
  refine tendsto_nhds_unique ((tendsto_reduction_apply _ a b).comp hp') ?_
  refine (root_limit hν B.continuous_factor (sideFactor_depends s B.rot)
    (sideFactor_pos s B.rot) a hp hp').congr' (.of_forall fun n => ?_)
  change _ = reduction (data ν) (s ∪ t) (p n \ (s ∪ t)) a b
  rw [reduction_apply,decompose a (p n \ (s ∪ t)) (integrable_root (continuous_pair B.continuous_factor) _ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [entry,entry,B.mass hν hd h disjoint_sdiff_self_right z]
  exact Bits.identity a z ((continuous_pair B.continuous_factor).integrable_of_hasCompactSupport
    (.of_compactSpace _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gate
end
