module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tag
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! The initial private law is genuinely invariant for the
signed action, before iteration and without modifying the magnetic
cluster or averaging its law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Recovery.Letter Recovery.Letter.Restart.Symmetry
open Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology

variable {A : Type} [Fintype A] {q r n : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ρ : Group3 →* Equiv.Perm A} {g : ↥(box n) → RealTest}
open QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root (embed)

theorem transformed_test (u : Space) (s : Recovery.Letter.Restart.Symmetry.Spin) (i : Site) (j : Fin 2)
    (f g : RealTest) (hg : ∀ x, g (point u x) = f x) :
    spatial u (internal s (Reference.translate i (componentTest (N := 2) j f))) =
      s.sign j • Reference.translate (site u i) (componentTest (N := 2) (s.perm j) g) := by
  apply SchwartzMap.ext
  intro x
  change spin s (componentTest (N := 2) j f ((point_linear u).symm x - embed i)) =
    s.sign j • componentTest (N := 2) (s.perm j) g (x - embed (site u i))
  have he : x - embed (site u i) = point u ((point_linear u).symm x - embed i) := by
    rw [embed_site,← point_linear_apply,← point_linear_apply,map_sub,
      LinearIsometryEquiv.apply_symm_apply]
  rw [spin_component,he]
  let y := (point_linear u).symm x - embed i
  exact congrArg (fun a : ℝ =>
    s.sign j • a • EuclideanSpace.single (s.perm j) (1 : ℝ)) (hg y).symm

theorem transformed_read (ha : Adapted f R ρ) (hψ : Invariant ψ)
    (u : Group3) (ω : Field 2) (i : Site) :
    Vector.read (Tag.tests ψ f) ((transform u ω).comp (Reference.translate i)) =
      (Signed.pair (row q r u.1).optionCongr u.2).vector
        (Vector.read (Tag.tests ψ f) (ω.comp (Reference.translate (site u.1 i)))) := by
  funext k
  rw [Signed.pair_vector]
  let φ := Tag.tests ψ f
  have he (j : Option (Piece.Row q r)) (x : Piece.Position) :
      φ ((row q r u.1).optionCongr j) (point u.1 x) = φ j x := by
    cases j with
    | none => exact hψ u.1 x
    | some j => exact ha.profile u.1 j x
  change ω (spatial u.1 (internal u.2 (Reference.translate i
    (componentTest (N := 2) k.2 (φ k.1))))) =
      u.2.sign k.2 * ω (Reference.translate (site u.1 i)
        (componentTest (N := 2) (u.2.perm k.2) (φ ((row q r u.1).optionCongr k.1))))
  rw [transformed_test _ _ _ _ _ _ (he k.1),map_smul,smul_eq_mul]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Tag.Gain} {ε d : ℝ}
    {μ : FieldLaw 2} {Δ : ℝ} {S : LatticeFamily} {p : RealTest}

theorem invariant_initial (h : Tag.Fits ν ε f R e d) (ha : Adapted f R ρ) (hψ : Invariant ψ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hμ : μ ∈ clusterLaws ν S p)
    (hc : ConformalLaw μ Δ) (a freq : ℝ) (u : Group3) :
    let P := (reader h ψ freq).sensor.draw (μ.map fun ω => a • ω)
    P.map (Layer.relabel (site u.1) (bits ρ u)) = P := by
  intro P
  refine invariant_draw (reader h ψ freq).sensor
    (transform_preserving hc (Equator.Rigid.cluster_orthogonal hν hS hμ) u a) ?_
  intro ω i w
  change (Tag.channel e R freq (Vector.read (Tag.tests ψ f)
    ((transform u ω).comp (Reference.translate i)))).mass ((bits ρ u).symm w) =
      (Tag.channel e R freq (Vector.read (Tag.tests ψ f)
        (ω.comp (Reference.translate (site u.1 i))))).mass w
  rw [transformed_read ha hψ]
  exact ha.tagged u e freq _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
