module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Last
import Mathlib.Tactic.Linarith

/-! The terminal graph layer stays in the logarithm disk for all sufficiently small radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Reference Reference.Tuning Finset Translation.Vacuum
open Projection (Canvas)
open scoped Classical Topology

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}

namespace Table

variable (t : Table c ι σ)

open Real (exp)

theorem closing (hc : ‖ι‖ ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ R B C L : ℝ, 0 < R → R ≤ r → 0 ≤ B →
      1 ≤ (t.count:ℝ)*B → Cauchy.price R (3/2*B) ≤ C → 2*(3/2*B)/R ≤ L →
      Terminal.Control t.total ι t.layer.Z t.layer.sign R B C L t.layer.count := by
  have he : ContinuousAt (fun z => ‖t.total z - 1‖ * exp 1) 0 :=
    ((t.analytic 0).continuousAt.sub continuousAt_const).norm.mul continuousAt_const
  have hn : ∀ᶠ z in 𝓝 0, ‖t.total z - 1‖ * exp 1 < 1 :=
    he.eventually (gt_mem_nhds (by simp [t.zero]))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r/6,by linarith,fun R B C L hR hR' hB hvol hs ht =>
    ⟨hR,t.positive,hB,hvol,hc,fun x _ => t.extension x,?_,t.symmetry,
     fun z _ => t.analytic z,?_,hs,ht⟩⟩
  · rw [t.measured,map_zero,t.zero,Complex.one_re]
  · intro z hz
    apply le_of_lt
    apply h
    rw [Metric.mem_ball,dist_zero_right]
    linarith

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
