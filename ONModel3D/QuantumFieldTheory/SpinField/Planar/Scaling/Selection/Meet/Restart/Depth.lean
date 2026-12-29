module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Depth.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart

/-! Both chains have simultaneous magnetic visits on the same
terminal fields. A global sensor comparison on each fixed depth
transfers to the reference marker for both initial positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Depth

open Reference MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)

theorem visits (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (_hc : (joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ) (n : ℕ) :
    let D := fun L => combine (extent m n) (combine m L)
    let F := joint hν S p μ c
    ∃ X Y : Fin 2 → Sphere.Row,
      (∀ j, Sphere.Visit ν S F D (fun L => Tag.average (longer h ψ freq g m z t n L) j) (X j)) ∧
      (∀ j, Sphere.Visit ν S F D (fun L => Tag.average (shorter h ψ freq g m z t n L) j) (Y j)) := by
  have ht : Tendsto id (joint hν S p μ c) atTop :=
    tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  have hrow := Recovery.Letter.Restart.adjacent h freq (Tag.update ψ f R e freq g m z t)
    hν hS hp hμ (scales hΔ) ht (along.mono_left inf_le_left) hψ n
  choose X Y hX hY using hrow
  exact ⟨X,Y,hX,hY⟩

theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (ha : ∀ n, ∀ᶠ L in joint hν S p μ c, Tag.Match ν δ (row h ψ freq g m z t L n)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) (n : ℕ) :
    let D := fun L => combine (extent m n) (combine m L)
    let F := joint hν S p μ c
    Sphere.Wall.Near ν D F ψ e.val freq δ
      (fun L => Tag.average (longer h ψ freq g m z t n L)) ∧
    Sphere.Wall.Near ν D F ψ e.val freq δ
      (fun L => Tag.average (shorter h ψ freq g m z t n L)) := by
  have ht : Tendsto (combine m) (joint hν S p μ c) (joint hν S p μ c) :=
    revisit hν hS hp hμ hΔ hc m 1
  have hv := (ha (n+1)).and (ht.eventually (ha n))
  refine Filter.eventually_and.mp ?_
  filter_upwards [hv] with L hL
  let U := Tag.ideal ν ψ f R h.continuous e freq
  have he := comparison U (longer h ψ freq g m z t n L)
    (row h ψ freq g m z t L (n+1)) (same_width L n)
    (longer_read h ψ freq g m z t n L) hL.1
  have hi := Tag.ideal_calibrated ν ψ f R h.continuous e freq (combine (extent m n) (combine m L))
  exact ⟨hi.bound (he.global 0) 0,hi.bound (hL.2.global 0) 0⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Depth
