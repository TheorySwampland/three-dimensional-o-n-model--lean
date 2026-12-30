module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Scale

/-! Restrict the actual moment limit to powers of any odd integer.
The input width is exact at every level, so the normalization in
the limit uses the same real ratio as the magnetic tables. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical MeasureTheory Filter Stress Reference
open Selection.Letter.Packet.Field (marker)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Fusion.Odd
open scoped Topology RealInnerProductSpace

variable {B : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {φ : Group3 →* Equiv.Perm A} {W : Reader (A × Tag.Bits)}

theorem power_width (hB : _root_.Odd B) (n : ℕ) : width ((B^n-1)/2) = B^n := by
  obtain ⟨k,hk⟩ := (hB.pow : _root_.Odd (B^n))
  unfold width
  omega

theorem power_top (hB : 1 < B) : Tendsto (fun n : ℕ => (B^n-1)/2) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hB).eventually
    (eventually_ge_atTop (2*k+1))] with n hn
  omega

theorem Cell.power_pair (s : System Q Δ) (h : Cell (bits φ) W)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hf : Full (normalizedKernel Q) Δ) (hd : 0 ≤ Δ) (hB : 1 < B) (hodd : _root_.Odd B)
    (i : Fin 2) (a : Atom) :
    Tendsto (fun n : ℕ => ((B:ℝ)^n)^Δ * weight Δ *
      (∫ ω, marker W i (D Δ ((B^n-1)/2) ω) * outside Δ a ω ∂(normalizedLaw Q).toMeasure))
      atTop (𝓝 (coefficient s W *
        ⟪Magnet.state (normalizedKernel Q) Δ i,radial (normalizedKernel Q) Δ a.val⟫)) := by
  refine ((h.limit_pair s ho hf hd i a).comp (power_top hB)).congr (fun n => ?_)
  rw [Function.comp_apply,power_width hodd,Nat.cast_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
