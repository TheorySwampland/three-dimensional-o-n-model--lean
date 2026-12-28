module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit

/-! All normalization and accuracy checks along a true visit.
Every fixed restart depth uses the same box unit in the limit.
The local multiplier tends to one for the conformal exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ t : ℝ} {c : Spacing}

theorem visits (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (m k : ℕ) :
    HasFieldLimit (joint hν S p μ c)
      (fun L => law ν S (boxUnit hν) (mesh ((combine m)^[k] L)))
      (μ.map (fun ω => c.val • ω)) ∧
    Tendsto (fun L => Stair.multiplier ν m ((combine m)^[k] L) ((width m:ℝ)^Δ))
      (joint hν S p μ c) (𝓝 1) := by
  have ht : Tendsto id (joint hν S p μ c) atTop :=
    tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  exact Recovery.Letter.Unit.joint hν hS hp hμ (scales hΔ) ht
    (along.mono_left inf_le_left) (tendsto_comap.mono_left inf_le_right) m k

theorem prepare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (hψ : Pack.Probe (μ.map (fun ω => c.val • ω)) ψ) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ n : ℕ, ∃ g : ↥(box n) → RealTest, (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
      ∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
        Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L) := by
  obtain ⟨n,g,hg,h⟩ := menu hν hΔ hψ ht hu
  refine ⟨n,g,hg,fun m => ?_⟩
  have hv := visits hν hS hp hμ hΔ hc m
  exact h hS (inf_le_left.trans inf_le_left) (fun k => (hv k).1)
    (fun k => (hv k).2.eventually (Icc_mem_nhds (by norm_num) (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
