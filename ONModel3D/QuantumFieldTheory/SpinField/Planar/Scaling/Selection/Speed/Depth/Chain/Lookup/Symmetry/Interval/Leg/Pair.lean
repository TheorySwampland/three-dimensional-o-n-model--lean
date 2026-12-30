module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Cell

/-! Pair a letter probability or a signed bit with an arbitrary
reflected block of magnetic tests. The equality uses the actual
normalized field moments, including overlapping tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Radial (System inward_inner)
open Selection.Letter.Packet.Field.Annulus (Local)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Shear.Net.Window (Atom reflected radial)
open Stress.Shear.Net.Law (product_ae)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {φ : Group3 →* Equiv.Perm A} {P : Reader A} {W : Reader (A × Tag.Bits)}
    {H : Field 2 → ℝ} (s : System Q Δ)

def outside (Δ : ℝ) (a : Atom) (ω : Field 2) :=
  let b := (a.val.invert Δ).place Δ ball 0
  ∏ k, ω (b.tests k)

theorem outside_ae (a : Atom) :
    reflected s.regular.products Δ 0 ball a =ᵐ[(normalizedLaw Q).toMeasure] outside Δ a :=
  product_ae s.regular.products _

theorem pair (h : Local ball H) (a : Atom) :
    (∫ ω, H ω * outside Δ a ω ∂(normalizedLaw Q).toMeasure) =
      ⟪h.read s,radial (normalizedKernel Q) Δ a.val⟫ := by
  rw [Local.read,← inward_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.represents s,outside_ae s a] with ω hω ha
  rw [Real.inner_apply,hω,ha,mul_comm]

theorem Cell.mass_pair (h : Cell φ P) (b : A) (a : Atom) :
    (∫ ω, (P.law ω).mass b * outside Δ a ω ∂(normalizedLaw Q).toMeasure) =
      ⟪(h.mass b).read s,radial (normalizedKernel Q) Δ a.val⟫ :=
  pair s (h.mass b) a

theorem Cell.marker_pair (h : Cell (bits φ) W) (i : Fin 2) (a : Atom) :
    (∫ ω, marker W i ω * outside Δ a ω ∂(normalizedLaw Q).toMeasure) =
      ⟪read s (vector Q W i),radial (normalizedKernel Q) Δ a.val⟫ := by
  rw [local_read s (h.local_marker i)]
  exact pair s (h.local_marker i) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
