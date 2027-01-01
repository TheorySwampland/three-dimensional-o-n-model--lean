module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Spin

/-! Apply signed permutation equivariance to the actual marker, the reference sine and the magnetic probe. -/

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
open Reference
open Response.Block (Marks High Profile)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Letter.Packet.Field (FiniteReadout Near)
open Meet.Restart.Tagged
open Low (layer)
open scoped Classical

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {U V W : Reader (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {i j : Fin 2}
    {p a b : ℝ} {s : Data Q K Δ} {hg : Reference.Generates G Q}
    {ho : SignedLaw Q} [FiniteDimensional ℝ (layer K Δ p)]

variable {ψ : RealTest} {ξ : ℝ} {e : Tag.Gain}

theorem signed_mark_color (hU : FiniteReadout (bits ρ) U) {Z : Fin 2 → Sphere.Row}
    (hz : ∀ j, Marks U j (Z j)) : SignedColor s ho (fun j => mark s hg p (hz j)) := by
  refine SignedColor.cut (v := fun j => anchored s hg (hz j).1 (Response.Block.second (hz j) Q).1)
    ?_ p
  intro g j
  exact Permutation.anchored_action s ho hg _ _ _ _ g (Response.Block.color hU hz g j)

theorem signed_signal_color (h : Marker e ψ ξ U) (hψ : (Sphere.magnetic ψ).localCell) :
    SignedColor s ho (fun j => mark s hg p (h.signal hψ j)) := by
  refine SignedColor.cut (v := fun j => anchored s hg (h.signal hψ j).1
    (Response.Block.second (h.signal hψ j) Q).1) ?_ p
  intro g j
  exact Permutation.anchored_action s ho hg _ _ _ _ g (signal_action g j)

theorem signed_magnetic_color (hψ : (Sphere.magnetic ψ).localCell) :
    SignedColor s ho (magnetic s hg p hψ) := by
  refine SignedColor.cut (v := fun j => anchored s hg (spin_local hψ j) (spin_square s ψ j)) ?_ p
  intro g j
  refine Permutation.anchored_action s ho hg _ _ _ _ g ?_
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

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
