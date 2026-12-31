module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Value

/-! A single finite density now represents every bounded probe.
Its first factor reads only the exterior. The second is the
Boltzmann weight of a sum of translated square root patches. -/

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

def visible (v : Model Q Δ m A) {r : ℕ} (S : Finset Site)
    (x : (Fin r →₀ ℕ) → regular v.fixed) (y : ↥S → A) : MvPowerSeries (Fin r) ℝ :=
  fun d => Exterior.value v S y (x d)

theorem visible_coeff (v : Model Q Δ m A) {r : ℕ} (S : Finset Site)
    (x : (Fin r →₀ ℕ) → regular v.fixed) (y : ↥S → A) (d) :
    coeff d (visible v S x y) = Exterior.value v S y (x d) := rfl

def outside (D : ℕ) :=
  visible v (box (4*D)) (fun e => outer s e D)

def inside (D : ℕ) := visible v (box (4*D)) (positive s D).entry

def readout (D : ℕ) (a : (↥(box (4*D)) → A) → ℝ) :=
  ∑ y, MvPowerSeries.C (entries v.q (box (4*D)) y * a y) * (outside s D y * inside s D y)

theorem finite (D : ℕ) {x : regular v.fixed} (hx : Supported (box (2*D)) x) :
    reconstruction s D x =
      readout s D (fun y => Exterior.value v (box (4*D)) y x) := by
  ext j
  rw [reconstruction_coeff,readout,map_sum]
  simp only [coeff_C_mul]
  simp only [coeff_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  let z := times ((positive s D).entry b.2) x
  have h₀ : Supported (box (4*D)) ((positive s D).entry b.2) :=
    (positive_local s b.2 D).mono (Cut.box_subset (by omega))
  have h₁ := hx.mono (Cut.box_subset (show 2*D ≤ 4*D by omega))
  have h₂ : Supported (box (4*D)) (outer s b.1 D) :=
    (outer_local s b.1 D).mono sdiff_subset
  have he : term b.1 (shell s D) (Exterior.projection v D D z) = ⟪z.val,(outer s b.1 D).val⟫ :=
    (full v.estimates _ _ z.val).symm
  rw [he,value_pair (v := v) (h₀.times h₁) h₂]
  refine sum_congr rfl fun y _ => ?_
  rw [value_product (v := v) h₀ h₁]
  simp only [outside,inside,visible_coeff]
  ring

theorem finite_error (h : Protect v) (hf : Tame v f)
    (hs : ∀ D, Supported (box (2*D)) (f D)) :
    Fast (fun D => term d s.dynamics.Q (f D) -
      coeff d (readout s D (fun y => Exterior.value v (box (4*D)) y (f D)))) := by
  simpa only [fun D => finite s D (hs D)] using reconstruct s d h hf hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
