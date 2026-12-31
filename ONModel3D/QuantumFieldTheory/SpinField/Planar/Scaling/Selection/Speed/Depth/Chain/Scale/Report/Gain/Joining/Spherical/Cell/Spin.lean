module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Lower

/-! The projected magnetic probe is itself an equivariant two-color pair. Its first coordinate agrees exactly with the anchored window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference StatisticalMechanics
open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)
open Meet.Restart (shift preserving)
open UniqueCFT.Report (Law)
open Response.Block (Marks High)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Meet.Restart.Tagged
open Low (layer)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {W U : Reader (A × Tag.Bits)} {ψ : RealTest}
    {p r c C a b : ℝ} {j : Fin 2} {ρ : Group3 →* Equiv.Perm A}
    {s : Data Q K Δ} {hg : Reference.Generates G Q} {ho : Interaction.OrthogonalLaw Q}
    [FiniteDimensional ℝ (layer K Δ p)]

def spinRow (ψ : RealTest) (j : Fin 2) : Sphere.Row where
  index := Unit
  color _ := j
  test _ := ψ
  rule z := z ()
  continuous := continuous_apply _

theorem spin_local (hψ : (Sphere.magnetic ψ).localCell) (j : Fin 2) :
    (spinRow ψ j).localCell := hψ

theorem spin_square (s : Data Q K Δ) (ψ : RealTest) (j : Fin 2) : (spinRow ψ j).square Q := by
  change Integrable (fun ω => (ω (componentTest (N := 2) j ψ))^2) Q.toMeasure
  simpa only [Fin.prod_const] using s.products 2 (fun _ => componentTest (N := 2) j ψ)

def magnetic (s : Data Q K Δ) (hg : Reference.Generates G Q) (p : ℝ)
    [FiniteDimensional ℝ (layer K Δ p)] (hψ : (Sphere.magnetic ψ).localCell)
    (j : Fin 2) : Hall K Δ :=
  (layer K Δ p).starProjection (anchored s hg (spin_local hψ j) (spin_square s ψ j))

theorem magnetic_zero (hψ : (Sphere.magnetic ψ).localCell) :
    magnetic s hg p hψ 0 = Rank.whole K Δ p (image K Δ hψ) := by
  rw [Rank.whole_eq inferInstance,← anchored_image s hg hψ (moment s ψ 2)]
  rfl

theorem magnetic_color (hψ : (Sphere.magnetic ψ).localCell) :
    Color s ho (magnetic s hg p hψ) := by
  refine Color.cut (v := fun j => anchored s hg (spin_local hψ j) (spin_square s ψ j)) ?_ p
  intro g j
  refine Symmetry.anchored_action s ho hg _ _ _ _ g ?_
  intro ω
  change Omit.transform (1,g) ω (componentTest (N := 2) j ψ) =
    g.sign j * ω (componentTest (N := 2) (g.perm j) ψ)
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro z
  change Planar.Recovery.Letter.Restart.Symmetry.spin g
    (componentTest (N := 2) j ψ ((Planar.Recovery.Letter.Restart.Symmetry.point 1).symm z)) =
    g.sign j • componentTest (N := 2) (g.perm j) ψ z
  rw [map_one]
  exact Planar.Recovery.Letter.Restart.Symmetry.spin_component g j ψ z

theorem magnetic_high (hp : 0 ≤ p) (hx : Marks U j X)
    (hψ : (Sphere.magnetic ψ).localCell) (h : mark s hg p hx = c • magnetic s hg p hψ j) :
    High Q Δ p (Sphere.remainder X (spinRow ψ j) c) := by
  have hX := (Response.Block.second hx Q).1
  have hY := spin_square s ψ j
  intro t ht
  refine anchored_decay s hg (hx.1.join (spin_local hψ j) 1 (-c)) (hX.join hY 1 (-c)) hp ?_ ht
  have he : (layer K Δ p).starProjection (anchored s hg
      (hx.1.join (spin_local hψ j) 1 (-c)) (hX.join hY 1 (-c))) = 0 := by
    rw [subtract s hg hx.1 (spin_local hψ j) hX hY c,map_sub,map_smul]
    exact sub_eq_zero.mpr h
  exact (layer K Δ p).starProjection_apply_eq_zero_iff.mp he

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
