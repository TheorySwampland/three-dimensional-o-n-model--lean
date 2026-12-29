module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Root.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Definition

/-! A finite table acts on the actual wave state by its coordinate values
once the sample includes the table's digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset Filter
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Config} {s : Finset Bit}

private def sampledRoot (f : Row s → ℝ) (p : Light.Index) : Light.Wave.Layer p :=
  ∑ w : Row s, (f w : ℂ) • Light.Plane.sampleAtom p w

private theorem sampledRoot_eq (f : Row s → ℝ) (p : Light.Index) (hs : s ⊆ Light.Patch.total p) :
    sampledRoot f p = WithLp.toLp 2
      (fun z => (f (Light.Wave.restrictBits hs z) : ℂ) * Light.Wave.state.val p z) := by
  ext z
  change (∑ w : Row s, (f w : ℂ) • Light.Plane.sampleAtom p w).ofLp z =
    (f (Light.Wave.restrictBits hs z) : ℂ) * Light.Wave.state.val p z
  have hc (w : Row s) : (((f w : ℂ) • Light.Plane.sampleAtom p w).ofLp z) =
      (f w : ℂ) * (if Light.Wave.restrictBits hs z = w then Light.Wave.state.val p z else 0) := by
    rw [Light.Plane.sampleAtom,dite_eq_left hs]
    rfl
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp only [hc]
  rw [sum_eq_single (Light.Wave.restrictBits hs z)]
  · rw [ite_eq_left rfl]
  · intro w _ hw
    rw [ite_eq_right hw.symm,mul_zero]
  · simp

theorem rootTable_eventually (hν : IsFreeBoundaryState betaChi ν) (f : Row s → ℝ)
    (i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∃ hs : s ⊆ Light.Patch.total (i,n,k),
      ‖Light.Plane.restrict ν (i,n,k) (rootTable ν f) - WithLp.toLp 2
        (fun z => (f (Light.Wave.restrictBits hs z) : ℂ) * Light.Wave.state.val (i,n,k) z)‖ ≤ δ := by
  have hlim : Tendsto (fun p : Light.Index => ‖Light.Plane.restrict ν p (rootTable ν f) - sampledRoot f p‖)
      (Light.mesh (pure i)) (𝓝 0) := by
    have hterm := tendsto_finsetSum univ fun (w : Row s) (_ : w ∈ univ) =>
      (Light.Plane.atom_limit hν (pure i) w).const_mul |f w|
    have hs : Tendsto (fun p : Light.Index => ∑ w : Row s, |f w| *
        ‖Light.Plane.restrict ν p (Light.Plane.atom ν w) - Light.Plane.sampleAtom p w‖)
        (Light.mesh (pure i)) (𝓝 0) := by
      simpa only [mul_zero,sum_const_zero] using hterm
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun p => ?_) hs
    rw [rootTable,sampledRoot,map_sum,← sum_sub_distrib]
    simp only [map_smul,← smul_sub]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs])
  have hfit := Light.Edge.Coarse.eventually_total hν (pure i) s
  have hmesh : ∀ᶠ p : Light.Index in Light.mesh (pure i), ∃ hs : s ⊆ Light.Patch.total p,
      ‖Light.Plane.restrict ν p (rootTable ν f) - WithLp.toLp 2
        (fun z => (f (Light.Wave.restrictBits hs z) : ℂ) * Light.Wave.state.val p z)‖ ≤ δ := by
    filter_upwards [hfit,hlim.eventually (ge_mem_nhds hδ)] with p hp he
    exact ⟨hp,(sampledRoot_eq f p hp) ▸ he⟩
  exact eventually_pure.mp (Light.eventually_mesh.mp hmesh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
