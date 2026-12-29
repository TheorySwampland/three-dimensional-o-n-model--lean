module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Common
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Integral

/-! # Joint readings at moving sites

Translate the field by each physical displacement before testing it.
After the exact lattice change of variables a common weak limit gives
one answer on both meshes, including for coincident limiting centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftAt
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {I : Type} [Fintype I] {ν : Bond.State} {S : LatticeFamily}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {Q : FieldLaw 2} {X : I → Point 2} {z : ℕ → I → Site}

namespace Joint

private theorem sample_at (ν : Bond.State) (hS : IsRawField S)
    (p : RealTest) (a : Spacing) (Y : Bond.Test) (x : Site) (σ : SpinConfiguration 2) :
    Bond.sample ν hS p a Y (shiftAt x σ) =
      Y (transport (Stress.position a x) ((probeUnit ν S p a).val • S a σ)) := by
  let M (σ : SpinConfiguration 2) := (probeUnit ν S p a).val • S a σ
  suffices h : transport (Stress.position a x) (M σ) = M (shiftAt x σ) from congrArg Y h.symm
  apply ContinuousLinearMap.ext
  intro g
  let ht := ((lattice_scaled hS (probeUnit ν S p)) a).2
  have hh := (Equiv.addLeft x).hasSum_iff.mpr (ht σ (g.compSubConstCLM ℝ (Stress.position a x)))
  refine (hh.congr_fun ?_).unique (ht (shiftAt x σ) g)
  intro y
  have he : (fun i => a.val * (((x+y) i : ℤ) : ℝ)) - Stress.position a x =
      (fun i => a.val * (y i : ℝ)) := by
    funext i
    simp [Stress.position,mul_add]
  simp only [Function.comp_apply,Equiv.coe_addLeft,SchwartzMap.compSubConstCLM_apply,he,shiftAt]

private theorem limit (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (h : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hz : Centers u hu z X) (Y : I → Bond.Test) :
    Tendsto (scoreAt ν z (fun j => shade ν hS p u hu (Y j))) atTop
      (𝓝 (∫ ω, ∏ j, Y j (transport (X j) ω) ∂Q.toMeasure)) := by
  let F (t : I → Point 2) (ω : Field 2) := ∏ j, Y j (transport (t j) ω)
  have ht (j : I) : Continuous (fun p : Field 2 × (I → Point 2) => (p.2 j,p.1)) :=
    ((continuous_apply j).comp continuous_snd).prodMk continuous_fst
  have hc : Continuous (fun p : Field 2 × (I → Point 2) => F p.2 p.1) :=
    continuous_finsetProd _ fun j _ => (Y j).continuous.comp (continuous_transport.comp (ht j))
  have hb (t ω) : ‖F t ω‖ ≤ ∏ j, ‖Y j‖ := by
    unfold F
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => (Y j).norm_coe_le_norm _)
  refine (moving h hz (F := F) hc hb).congr fun n => ?_
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable
    (show Continuous (F _) from hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable]
  unfold scoreAt moment
  refine integral_congr_ae (ae_of_all _ fun σ => Finset.prod_congr rfl fun j _ => ?_)
  exact (sample_at ν hS p _ _ _ σ).symm

end Joint

theorem joint (hS : IsRawField S) (p : RealTest)
    (hU : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hV : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) atTop (𝓝 Q)) :
    Joint ν hS p u hu v hv := by
  intro I _ X Y
  exact ⟨_,fun _ h => Joint.limit ν hS p hU h Y,fun _ h => Joint.limit ν hS p hV h Y⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
