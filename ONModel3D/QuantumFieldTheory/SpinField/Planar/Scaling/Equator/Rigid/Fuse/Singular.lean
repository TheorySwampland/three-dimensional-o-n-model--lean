module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The pair singularity follows from the lower growth bound, with
no limiting exponent or conformal symmetry assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Collision Filter NonGaussian Reflect
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η : ℝ}

def Singular (K : Kernel 2) : Prop := ∀ a : Point 2, Tendsto (pair K a) (𝓝[≠] a) atTop

theorem radius_limit (a : Point 2) :
    Tendsto (fun b => radius (a-b)) (𝓝[≠] a) (𝓝[>] 0) := by
  have hc : Continuous (fun b => radius (a-b)) := by unfold radius; fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht := (hc.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    simpa [radius] using ht
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact radius_pos (sub_ne_zero.mpr (Ne.symm hb))

theorem line_limit {G : ℝ → ℝ} (hs : Thermal.Reheat.Strict G η) :
    Tendsto G (𝓝[>] 0) atTop := by
  obtain ⟨c, _, hc, _, hg⟩ := hs.growth
  have ht := (tendsto_rpow_atTop (add_pos one_pos hs.gap)).comp tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ ((ht.const_mul_atTop hc).atTop_mul_const (hs.positive 1 one_pos))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hr'
  simpa only [Function.comp_apply, one_div] using (hg r 1 hr (le_of_lt hr')).1

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hg hν hS hp hQ

theorem normalized_singular : Singular (normalizedKernel Q) := by
  intro a
  have ht := (line_limit (hg.strict hν hS hp hQ)).comp (radius_limit a)
  have hu := (inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hp hQ)))
  refine ((ht.const_mul_atTop (pow_pos hu 2)).const_mul_atTop two_pos).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [pair, normalizedKernel, radial hν hS hp hQ (Ne.symm hb)]
  rfl

theorem normalized_bounded : Bounded (normalizedKernel Q) := by
  obtain ⟨u, hu, hl⟩ := realization hν hS hp hQ
  refine bounded hν (fun j => ⟨_, _, ?_, sites_eq ν j⟩) (sites_along hg hν hS hp hu hl)
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
end
