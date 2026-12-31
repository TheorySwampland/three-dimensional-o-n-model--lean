module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Calibration

/-! The sine marker is an explicit local row, even for a rebased reader. Its two projected components have the full signed transformation law. -/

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
    {ho : Interaction.OrthogonalLaw Q} [FiniteDimensional ℝ (layer K Δ p)]

variable {e : Tag.Gain} {ψ : RealTest} {ξ : ℝ}

def signal (e : Tag.Gain) (ψ : RealTest) (ξ : ℝ) (j : Fin 2) : Sphere.Row where
  index := Unit
  color _ := j
  test _ := ψ
  rule z := e.val * Real.sin (ξ * z ())
  continuous := by fun_prop

theorem signal_apply (e : Tag.Gain) (ψ : RealTest) (ξ : ℝ) (j : Fin 2) (ω : Field 2) :
    (signal e ψ ξ j).apply ω =
      e.val * Real.sin (ξ * ω (componentTest (N := 2) j ψ)) := rfl

theorem signal_local (hψ : (Sphere.magnetic ψ).localCell) (e : Tag.Gain) (ξ : ℝ) (j : Fin 2) :
    (signal e ψ ξ j).localCell := hψ

theorem Marker.signal (h : Marker e ψ ξ U) (hψ : (Sphere.magnetic ψ).localCell) (j : Fin 2) :
    Marks U j (Cell.signal e ψ ξ j) := ⟨signal_local hψ e ξ j,fun ω => h ω j⟩

theorem signal_action (g : Internal) (j : Fin 2) (ω : Field 2) :
    (signal e ψ ξ j).apply (Omit.transform (1,g) ω) =
      g.sign j * (signal e ψ ξ (g.perm j)).apply ω := by
  have he : Omit.transform (1,g) ω (componentTest (N := 2) j ψ) =
      g.sign j * ω (componentTest (N := 2) (g.perm j) ψ) := by
    rw [← smul_eq_mul,← map_smul]
    apply congrArg ω
    apply SchwartzMap.ext
    intro z
    change Recovery.Letter.Restart.Symmetry.spin g
      (componentTest (N := 2) j ψ ((Recovery.Letter.Restart.Symmetry.point 1).symm z)) =
      g.sign j • componentTest (N := 2) (g.perm j) ψ z
    rw [map_one]
    exact Recovery.Letter.Restart.Symmetry.spin_component g j ψ z
  rw [signal_apply,signal_apply,he]
  cases hf : g.flip j <;> simp [Signed.sign,hf]

theorem signal_color (h : Marker e ψ ξ U) (hψ : (Sphere.magnetic ψ).localCell) :
    Color s ho (fun j => mark s hg p (h.signal hψ j)) := by
  refine Color.cut (v := fun j => anchored s hg (h.signal hψ j).1
    (Response.Block.second (h.signal hψ j) Q).1) ?_ p
  intro g j
  exact Symmetry.anchored_action s ho hg _ _ _ _ g (signal_action g j)

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
