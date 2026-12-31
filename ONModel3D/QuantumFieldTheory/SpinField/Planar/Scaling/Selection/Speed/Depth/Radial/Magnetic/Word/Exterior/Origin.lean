module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Uniform

/-! The exterior factor is already normalized at zero. It is
constant on the fibers of the exterior restriction, coefficient
by coefficient and hence on the entire real arc. -/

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
local notation "V" => table v.estimates L

open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)

open Module MvPowerSeries
open Profile (Realizes scalar)
open Letter.Center (reading)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction testNorm)
variable {r : ℕ} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "J" => Fin r →₀ ℕ

variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)

theorem value_restrict {S T : Finset Site} (h : S ⊆ T) {x : regular v.fixed}
    (hx : Supported S x) (y : ↥T → A) :
    Exterior.value v T y x = Exterior.value v S (project h y) x := by
  conv_lhs => rw [← recover (v := v) hx]
  exact (source v.fixed).average_expand h _ y

theorem visible_one (x : (Fin r →₀ ℕ) → regular v.fixed)
    (h : x 0 = ⟨_,regular_one v.estimates⟩) {S : Finset Site} (y : ↥S → A) :
    constantCoeff (visible v S x y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,visible_coeff,h]
  exact (source v.fixed).average_one S y

theorem outer_zero (s : Setup v r) (D : ℕ) :
    outer s 0 D = ⟨_,regular_one v.estimates⟩ := by
  have he : term 0 (shell s D) = Meet.Restart.Layer.average v.fixed := by
    rw [shell,lift_initial,s.dynamics.law.initial,(negative s D).initial,multiply_one v.estimates]
    rfl
  rw [outer,he]
  apply Subtype.ext
  let S := curtain D D
  have hc (x : ↥S → A) : ratio v.estimates (Meet.Restart.Layer.average v.fixed) S x = 1 :=
    div_eq_of_eq_mul ((source v.fixed).positive S x).ne' (by rw [one_mul]; exact (source v.fixed).law_word ..)
  change (Hilbert.tests v.q).expand S (ratio v.estimates (Meet.Restart.Layer.average v.fixed) S) = _
  rw [show ratio v.estimates (Meet.Restart.Layer.average v.fixed) S = (fun _ => 1) from funext hc]
  exact (Meet.Erase.expand_const v.fixed S 1).trans (one_smul ℝ _)

theorem outside_equal (s : Setup v r) (D : ℕ) {x y : ↥(box (4*D)) → A}
    (h : project (show curtain D D ⊆ box (4*D) from sdiff_subset) x =
      project (show curtain D D ⊆ box (4*D) from sdiff_subset) y) :
    outside s D x = outside s D y := by
  ext d
  unfold outside
  rw [visible_coeff,visible_coeff,
    value_restrict (v := v) sdiff_subset (outer_local s d D) x,
    value_restrict (v := v) sdiff_subset (outer_local s d D) y]
  exact congrArg (fun u => Exterior.value v (curtain D D) u (outer s d D)) h

include hr ha in
theorem outside_one (D : ℕ) (y : ↥(box (4*D)) → A) :
    PowerSeries.constantCoeff (link a ρ (outside s D y)) = 1 := by
  rw [link_zero hr ha]
  exact visible_one (v := v) _ (outer_zero s D) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
