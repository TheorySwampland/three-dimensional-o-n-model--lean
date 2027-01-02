module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Flip
import Mathlib.Tactic.Ring

/-! Reflection of the actual physical test moves its charged packet to
the partner cell at the identical price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

open Finset
open Atlas.Cell (child Digit)
variable {n b : ℕ}

open Atlas (origin)
open Atlas.Resolution (unit_mirror mirror_origin)
open Letter.Packet.Field.Plane (mirrorTest mirror_test_apply)
open Spherical.Projection

local notation "J" => Collision.Mirror.point ((1:ℝ)/2)

theorem flip_point (x : Point 2) : (J) x = Atlas.reflect (x-origin) + origin := by
  rw [← mirror_origin,sub_add_cancel]

theorem flip_volume : MeasurePreserving (J) := by
  have h := (measurePreserving_add_right (volume : Measure (Point 2)) origin).comp
    (Reflected.volume_reflect.comp
      (measurePreserving_sub_right (volume : Measure (Point 2)) origin))
  rw [show (J) = (fun y => y+origin) ∘ Atlas.reflect ∘ (fun x => x-origin) from
    funext flip_point]
  exact h

theorem flip_source (a : Spacing) (δ : ℝ) (f : SpinTest 2) (i : Fin 2) (x : Point 2) :
    source δ a (mirrorTest f) i ((J) x) = source δ a f i x := by
  rw [source,mirror_test_apply,Collision.Mirror.point_involutive,source,conversion,
    conversion,flip_point,add_sub_cancel_right,unit_mirror]

theorem flip_one (r : ℝ) (i : Fin 2) (x : Point 2) :
    one M r i ((J) x) = (one M r i x).mirror := by
  have hz : Atlas.reflect 0 = 0 := by ext; simp [Atlas.reflect]
  have hi : Graph.mirrorItem (.inl (0,tick M r,i)) = .inl (0,tick M r,i) := by
    change Sum.inl (Atlas.reflect 0,tick M r,i) = _
    rw [hz]
  apply Graph.code.injective
  refine congrArg (fun a : (Fin 1 → Item) × Graph.Poles 1 => (⟨1,a⟩ : Graph.Code)) ?_
  exact Prod.ext (funext fun _ => hi.symm)
    (Subtype.ext (funext fun _ => Atlas.embed_reflect x))

variable {M} (s : Atlas.Resolution) (N : ℕ) (j : Cell (s.width N))
    (h : Admissible M (1/(s.width N:ℝ)) δ)

local notation "σ" => (1/(s.width N:ℝ))

theorem flip_weight (f : SpinTest 2) (i : Fin 2) (x : Point 2) :
    ((partition s N).part j.mirror).weightAt M δ (mirrorTest f) i ((J) x) =
    ((partition s N).part j).weightAt M δ f i x := by
  have hp : s.pair N ((Atlas.number _).symm j) = (Atlas.number _).symm j.mirror := by
    change (Atlas.number _).symm (Cell.mirror (Atlas.number _ ((Atlas.number _).symm j))) = _
    rw [Equiv.apply_symm_apply]
  have ht := (s.window N).reflects ((Atlas.number _).symm j) x
  rw [hp] at ht
  rw [Disk.weightAt,Disk.weightAt,Disk.amount,Disk.amount,flip_source,flip_one,Reflected.price]
  exact congrArg (fun y => y*source δ (tick M σ) f i x * M.price σ (one M σ i x)) ht

theorem flip_packet (f : SpinTest 2) :
    ((partition s N).part j.mirror).packet h (mirrorTest f) =
      Reflected.reflect (((partition s N).part j).packet h f) := by
  rw [Disk.packet_apply,Disk.packet_apply,map_sum]
  refine sum_congr rfl fun i _ => Letter.Period.Magnetic.N.ext fun T => ?_
  let d := (partition s N).part j.mirror
  have hi := d.paired h (mirrorTest f) i T
  rw [Disk.channel_eval,Reflected.reflect,Letter.Period.Magnetic.N.eval_reindex,Disk.channel_eval]
  have hm := hi.aestronglyMeasurable
  rw [← flip_volume.map_eq] at hm
  conv_lhs => rw [← flip_volume.map_eq,integral_map flip_volume.measurable.aemeasurable hm]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [d,flip_weight,flip_one,Letter.Period.Magnetic.N.pre_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
