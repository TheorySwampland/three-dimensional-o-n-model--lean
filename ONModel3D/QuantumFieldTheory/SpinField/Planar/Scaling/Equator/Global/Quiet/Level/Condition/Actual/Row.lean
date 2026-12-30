module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding

/-! Fix the physical mesh. First take all angle digits and then
exhaust the free lattice. Testing on any vacuum cylinder gives the
normalized upper insertion in the infinite spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Filter MeasureTheory Critical StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config reflect continuous_reflect)
open Equator.Prior (flat)
open Equator.Plane (Bit block block_mono mem_block data sample layer)
open Equator.Plane.Bridge (Row hit local_limit area)
open QFTInfra.Foundation (Point)
open scoped Topology ComplexInnerProductSpace

namespace Lattice

open Equator.Loop.Time.Light

variable {ν : ProbabilityMeasure Config} {s : Finset Bit} (z : Collision.UnitFn) (a : Spacing)
    {H : Point 2 → ℝ}

def wave (H : Point 2 → ℝ) (p : Index) : Wave.Layer p :=
  Wave.full (data (Turn.ensemble (sampled z a H p.2.1).law)) (Patch.total p)

theorem wave_norm (H : Point 2 → ℝ) (p : Index) : ‖wave z a H p‖ = 1 := Wave.norm_full _ _

theorem atom_row (hν : IsFreeBoundaryState betaChi ν) (hH : HasCompactSupport H)
    (i : ℕ) (x : Row s) :
    Tendsto (fun p => ⟪Plane.sampleAtom p x,wave z a H p⟫) (mesh (pure i))
      (𝓝 (((∫ σ in hit x, Real.exp (source z a H σ) ∂ν.toMeasure) /
        normalizer z a ν H : ℝ) : ℂ)) := by
  have hc := continuous_source z a hH
  let G := fun σ => Real.exp (source z a H σ + source z a H (reflect σ))
  have hg : Continuous G := (hc.add (hc.comp continuous_reflect)).rexp
  have ht : Tendsto sample atTop (𝓝 ν) :=
    (isFreeBoundaryState_iff_tendsto _ _ (fun _ => PhaseDiagram.XY.aligned)).mp hν
  have hn : Tendsto (fun n => ∫ σ, G σ ∂(sample n).toMeasure) atTop (𝓝 (∫ σ, G σ ∂ν.toMeasure)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (.mkOfCompact ⟨G,hg⟩)
  have hr := (local_limit hν x hc.rexp).div hn.sqrt (normalizer_pos z a ν hH).ne'
  have hr' := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  rw [tendsto_def]
  intro E hE
  obtain ⟨O,ho,hopen,hmem⟩ := mem_nhds_iff.mp hE
  apply eventually_mesh.mpr
  apply eventually_pure.mpr
  filter_upwards [hr'.eventually (hopen.mem_nhds hmem),half_eventually z a hH,
    Plane.shell_exhaust.eventually (eventually_ge_atTop s)] with n hn he hs
  have harea : area s ⊆ flat (layer n) := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image_of_mem _ (mem_block.mp (hs hb)).1
  let u := sampled z a H n
  have h₁ := entry_limit u (blank n) x ((eventually_ge_atTop n).mono fun k hk =>
    hs.trans (block_mono hk (Finset.Subset.refl _)))
  have h₂ := Complex.continuous_ofReal.continuousAt.tendsto.comp h₁
  rw [coefficient u x harea] at h₂
  unfold u at h₂
  rw [he] at h₂
  filter_upwards [h₂.eventually (hopen.mem_nhds hn)] with k hk
  exact ho ((atom_inner (sampled z a H n) x i k).symm ▸ hk)

end Lattice
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
end
