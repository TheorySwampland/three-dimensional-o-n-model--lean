module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Track

/-! Test the lowest odd layer directly by a reflected magnetic
packet. Shrinking the input reader has an exact physical meaning
for every sufficiently large odd width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical MeasureTheory Filter Stress Reference
open Selection.Letter.Packet.Field (marker)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus (Local fraction shrink shrink_eq fraction_unit shrink_small)
open Selection.Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Fusion.Odd
open Stress.Insertion.Radial (flow)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {φ : Group3 →* Equiv.Perm A} {W : Reader (A × Tag.Bits)} (s : System Q Δ)

theorem Cell.scaled_pair (h : Cell (bits φ) W) (i : Fin 2) (a : Atom) {m : ℕ}
    (hm : 2 < (width m:ℝ)) :
    (∫ ω, marker W i (D Δ m ω) * outside Δ a ω ∂(normalizedLaw Q).toMeasure) =
      ⟪flow (magneticExtension (normalizedKernel Q)) Δ (fraction m).val
        (read s (vector Q W i)),radial (normalizedKernel Q) Δ a.val⟫ := by
  let H := h.local_marker i
  let Y := H.scale Δ m (shrink_eq ball m)
  have hr := (shrink_small ball hm).trans (half_le_self ball.property.le)
  have hy : Y.read s = H.read s := H.read_scale s m (shrink_eq ball m)
  have he := pair s (Y.enlarge hr) a
  rw [Y.nested s (R := ball) (t := fraction m) rfl (fraction_unit hm).2,hy] at he
  rw [local_read s H]
  exact he

theorem Cell.limit_pair (h : Cell (bits φ) W)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hf : Full (normalizedKernel Q) Δ) (hd : 0 ≤ Δ) (i : Fin 2) (a : Atom) :
    Tendsto (fun m => (width m:ℝ)^Δ * weight Δ *
      (∫ ω, marker W i (D Δ m ω) * outside Δ a ω ∂(normalizedLaw Q).toMeasure))
      atTop (𝓝 (coefficient s W *
        ⟪Magnet.state (normalizedKernel Q) Δ i,radial (normalizedKernel Q) Δ a.val⟫)) := by
  have hw : Tendsto (fun m => (width m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m => show m ≤ width m by unfold width; omega) tendsto_id)
  have hu : Tendsto (fun m => (fraction m).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw.inv_tendsto_atTop,.of_forall fun m => (fraction m).property⟩
  have he := ((h.leading s ho hf hd i).comp hu).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := radial (normalizedKernel Q) Δ a.val))
  rw [real_inner_smul_left] at he
  refine he.congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 2)] with m hm
  rw [h.scaled_pair s i a hm]
  simp only [Function.comp_apply,Layer.normalized,smul_apply,map_smul,real_inner_smul_left,
    fraction,Real.inv_rpow (Nat.cast_nonneg (width m)),inv_inv,mul_assoc]
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
