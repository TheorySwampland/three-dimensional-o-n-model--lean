module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Color

/-! Compute scalar errors using the ordinary second moment of the difference of the two mark rows. -/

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

def mark (s : Data Q K Δ) (hg : Reference.Generates G Q) (p : ℝ)
    [FiniteDimensional ℝ (layer K Δ p)] (h : Marks U j X) : Hall K Δ :=
  (layer K Δ p).starProjection (anchored s hg h.1 (Response.Block.second h Q).1)

theorem mark_mem (h : Marks U j X) : mark s hg p h ∈ layer K Δ p :=
  (layer K Δ p).starProjection_apply_mem _

theorem mark_bound (hx : Marks U i X) (hy : Marks V j Y) (a : ℝ) :
    ‖mark s hg p hx - a • mark s hg p hy‖^2 ≤
      Sphere.Row.pair Q (Sphere.remainder X Y a) (Sphere.remainder X Y a) := by
  unfold mark
  rw [← map_smul,← map_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((layer K Δ p).norm_starProjection_apply_le _) 2).trans (difference s hg _ _ _ _ a)

theorem mark_high (hp : 0 ≤ p) (hx : Marks U i X) (hy : Marks V j Y)
    (h : mark s hg p hx = a • mark s hg p hy) : High Q Δ p (Sphere.remainder X Y a) := by
  have hX := (Response.Block.second hx Q).1
  have hY := (Response.Block.second hy Q).1
  intro t ht
  refine anchored_decay s hg (hx.1.join hy.1 1 (-a)) (hX.join hY 1 (-a)) hp ?_ ht
  have he : (layer K Δ p).starProjection (anchored s hg (hx.1.join hy.1 1 (-a)) (hX.join hY 1 (-a))) = 0 := by
    rw [subtract s hg hx.1 hy.1 hX hY a,map_sub,map_smul]
    exact sub_eq_zero.mpr h
  exact (layer K Δ p).starProjection_apply_eq_zero_iff.mp he

theorem mark_difference (hx : Marks U i X) (hy : Marks V j Y)
    {z : Hall K Δ} (hx' : mark s hg p hx = a • z) (hy' : mark s hg p hy = b • z) :
    (a-b)^2 * ‖z‖^2 ≤ Sphere.Row.pair Q (Sphere.remainder X Y 1) (Sphere.remainder X Y 1) := by
  have h := mark_bound (s := s) (hg := hg) (p := p) hx hy 1
  rwa [hx',hy',one_smul,← sub_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h

theorem mark_color (hU : FiniteReadout (bits ρ) U) {Z : Fin 2 → Sphere.Row}
    (hz : ∀ j, Marks U j (Z j)) : Color s ho (fun j => mark s hg p (hz j)) := by
  refine Color.cut (v := fun j => anchored s hg (hz j).1 (Response.Block.second (hz j) Q).1)
    ?_ p
  intro g j
  exact Symmetry.anchored_action s ho hg _ _ _ _ g (Response.Block.color hU hz g j)

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
