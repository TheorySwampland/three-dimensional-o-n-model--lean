module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Reconstruct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Interpolation

/-! Read regular variables directly on their finite support.
The reading commutes with multiplication on this support, and
its moments are exactly the moments of the original test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)
local notation "X" => regular v.fixed
local notation "V" => table v.estimates L

open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)
variable {f g : ℕ → regular v.fixed}

open Reference.Action
open Reference.LocalTest renaming Density → Tilt
open Insertion (supported_boltzmann)
variable {r : ℕ} (s : Setup v r) (d : Fin r →₀ ℕ)

open Module MvPowerSeries
open Letter.Center (reading)
variable {S : Finset Site}

def value (v : Model Q Δ m A) (S : Finset Site) (y : ↥S → A)
    (x : regular v.fixed) := (source v.fixed).average S y x.val

theorem recover {x : regular v.fixed} (hx : Supported S x) :
    cylinder v.fixed (fun y => value v S y x) = x := by
  apply Subtype.ext
  rw [Supported,Sample.localize_apply,Sample.projection] at hx
  exact hx

theorem value_cylinder (v : Model Q Δ m A) (a : (↥S → A) → ℝ) (y : ↥S → A) :
    value v S y (cylinder v.fixed a) = a y := (source v.fixed).average_expand (Subset.refl _) _ _

theorem value_product {x z : regular v.fixed} (hx : Supported S x) (hz : Supported S z)
    (y : ↥S → A) :
    value v S y (times x z) = value v S y x * value v S y z := by
  let a := fun y => value v S y x
  let b := fun y => value v S y z
  have he : times x z = cylinder v.fixed (fun y => a y * b y) := by
    have ha : ⇑x.val =ᵐ[v.q.toMeasure] a ∘ S.restrict := by
      conv_lhs => rw [← recover (v := v) hx]
      exact Meet.Terminal.evaluate_word v.q S a
    have hb : ⇑z.val =ᵐ[v.q.toMeasure] b ∘ S.restrict := by
      conv_lhs => rw [← recover (v := v) hz]
      exact Meet.Terminal.evaluate_word v.q S b
    apply Subtype.ext
    apply Lp.ext
    refine (times_ae ..).trans ?_
    filter_upwards [ha,hb,Meet.Terminal.evaluate_word v.q S (fun y => a y * b y)] with w hw hw' h
    change x.val w * z.val w = ((Hilbert.tests v.q).expand S _) w
    rw [hw,hw',h]
    rfl
  rw [he,value_cylinder]

theorem value_pair {x z : regular v.fixed} (hx : Supported S x) (hz : Supported S z) :
    ⟪x.val,z.val⟫ = ∑ y, entries v.q S y * (value v S y x * value v S y z) := by
  conv_lhs => rw [← recover (v := v) hx,← recover (v := v) hz]
  exact (Meet.Fisher.expand_pair (source v.fixed).positive _ _).symm

theorem value_moment {x : regular v.fixed} (hx : Supported S x) {p : ℕ} (hp : 0 < p) :
    ∑ y, entries v.q S y * |value v S y x|^p = moment p x ^ p := by
  let a := fun y => value v S y x
  have he := Meet.Erase.expand_law v.fixed S (fun y => |a y|^p)
  rw [Meet.Restart.Layer.law_integral] at he
  rw [Insertion.moment_integral _ hp]
  have ha : ⇑x.val =ᵐ[v.q.toMeasure] a ∘ S.restrict := by
    conv_lhs => rw [← recover (v := v) hx]
    exact Meet.Terminal.evaluate_word v.q S a
  refine (he.symm.trans (integral_congr_ae ?_))
  filter_upwards [Meet.Terminal.evaluate_word v.q S (fun y => |a y|^p),ha] with w hw hx
  rw [hw,hx,Real.norm_eq_abs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
