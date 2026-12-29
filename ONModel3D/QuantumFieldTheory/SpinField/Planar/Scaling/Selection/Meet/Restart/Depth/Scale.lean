module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Together
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Radial

/-! Restarting both tables a fixed number of times preserves
the joint visit filter. This gives the dilation control at every
terminal width with the original box normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Depth

open Reference MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}

theorem width_eq (m n : ℕ) :
    (fun L => combine (extent m n) (combine m L)) = (combine m)^[n+2] := by
  funext L
  rw [Tag.extent_eq,Function.iterate_succ_apply _ (n+1)]

theorem tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (m n : ℕ) :
    Tendsto (fun L => combine (extent m n) (combine m L)) (joint hν S p μ c) atTop := by
  rw [width_eq]
  exact (revisit hν hS hp hμ hΔ hc m (n+2)).mono_right (inf_le_left.trans inf_le_left)

theorem dilation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (m n : ℕ) :
    Sphere.Wall.Dilation ν (fun L => combine (extent m n) (combine m L))
      (joint hν S p μ c) Δ := by
  rw [width_eq]
  intro r
  have ht := (Tagged.visits hν hS hp hμ hΔ hc r 0).2.comp
    (revisit hν hS hp hμ hΔ hc m (n+2))
  exact (ht.abs.eventually_le_const (by norm_num : |(1:ℝ)| < 2))

theorem field (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (m n : ℕ) :
    HasFieldLimit (joint hν S p μ c)
      (fun L => law ν S (Pack.boxUnit hν) (Bump.mesh (combine (extent m n) (combine m L))))
      (μ.map (fun ω => c.val • ω)) := by
  have he (L) : combine (extent m n) (combine m L) = (combine m)^[n+2] L :=
    congrFun (width_eq m n) L
  simp_rw [he]
  exact (Tagged.visits hν hS hp hμ hΔ hc m (n+2)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Depth
