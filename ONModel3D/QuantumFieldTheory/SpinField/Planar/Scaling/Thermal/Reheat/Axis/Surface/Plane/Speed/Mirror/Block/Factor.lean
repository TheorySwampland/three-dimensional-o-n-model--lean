module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Entry

/-! A finite digit gate carries the correct one-sided Gibbs weight
on every finer row, including extra digits at the same sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Set
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row pair area hit measurable_hit observed_hit continuous_pair entry decompose)
open Recovery.Plane.Sheet.Mirror (reflection reflection_read Gate gate alignedRows hit_union)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae project bounded_memLp)
open Recovery.Plane.Sheet.Mirror.Block (Reading vector vector_ae measurable_read bound_read
  compress compress_ae read_memLp mask mask_bound norm_mask mirror_hit reflect_twice
  change_read seed seed_refine compress_seed)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

variable {s t : Finset Bit}

open UniqueCFT.Entropy
open Equator.Plane.Bridge.Bits (integrable_root)

variable {x y : Row s} (B : Gate x y)

def factor : Config → ℝ := Surface.Bridge.sideFactor β s B.rot

theorem continuous_factor : Continuous (factor β B) :=
  Surface.Bridge.sideFactor_continuous β _ _

theorem tilt {f : Config → ℂ} (hf : Measurable f) :
    (∫ σ, (pair (factor β B) σ : ℂ) * f (B.change σ) ∂μ) =
      ∫ σ, f σ ∂μ := by
  have he := map_turn_reweight (XY.freeState_gibbs β) (area s) B.rot
  have hi := integral_map («μ» := reweight μ (changeWeight β (area s) B.rot))
    B.continuous_change.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [Gate.change,he,reweight,integral_withDensity_eq_integral_toReal_smul
    (changeWeight β (area s) B.rot).continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) hi.symm
  dsimp only [factor]
  rw [Surface.Bridge.sideFactor_pair,ENNReal.toReal_ofReal (changeWeight_pos ..).le,Complex.real_smul]
  rfl

variable {a b : Row (s ∪ t)}

/-- The outside record is unchanged. This also holds for further
digits at the very sites where the rotations are performed. -/
theorem mass
    (hd : Disjoint s t) (h : alignedRows x y a b) {u : Finset Bit}
    (hu : Disjoint (s ∪ t) u) (z : Row u) :
    (μ).real (hit b ∩ hit z) =
      ∫ σ in hit a ∩ hit z, pair (factor β B) σ ∂μ := by
  have ha := (measurable_hit a).inter (measurable_hit z)
  have hb := (measurable_hit b).inter (measurable_hit z)
  have he := tilt β B (show Measurable ((hit b ∩ hit z).indicator (fun _ => (1:ℂ))) from measurable_const.indicator hb)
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
theorem local_entry
    (hd : Disjoint s t) (h : alignedRows x y a b) :
    localState (data ρ) (s ∪ t) a b = ∫ σ in hit a, (factor β B) σ ∂μ := by
  obtain ⟨p,hp,hp'⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Bit)
  refine tendsto_nhds_unique ((tendsto_reduction_apply _ a b).comp hp') ?_
  refine (Surface.Bridge.root_limit β (continuous_factor β B) (Surface.Bridge.sideFactor_depends β s B.rot)
    (Surface.Bridge.sideFactor_pos β s B.rot) a hp hp').congr' (.of_forall fun n => ?_)
  change _ = reduction (data ρ) (s ∪ t) (p n \ (s ∪ t)) a b
  rw [reduction_apply,decompose a (p n \ (s ∪ t)) (integrable_root (continuous_pair (continuous_factor β B)) _ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [entry,entry,mass β B hd h disjoint_sdiff_self_right z]
  exact Equator.Plane.Bridge.Bits.identity a z ((continuous_pair (continuous_factor β B)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block
end
