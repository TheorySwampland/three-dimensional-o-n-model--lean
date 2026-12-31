module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Pieces

/-! Choose a polynomial majorant simultaneously for every
retained set of centers by maximizing at each window size. -/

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

open Density (Moments)

section
variable (a ρ)

def retained (D : ℕ) (U : Finset Site) (y : sheet D A) :=
  link a ρ (outside s D y) * link a ρ (piece s D U y)

theorem all_retained (D : ℕ) : retained a ρ D (box D) = multiplier a ρ D := by
  funext y
  rw [retained,piece_full]
  rfl

def fee (M p D : ℕ) (U : Finset Site) :=
  ∑ y, entries v.q (box (4*D)) y * testNorm M 1 (retained a ρ D U y)^p
end

include hr ha hk

theorem piece_moments {U : ℕ → Finset Site} (hu : ∀ D, U D ⊆ box D) :
    Moments id (fun D => entries v.q (box (4*D)))
      (fun D y => testNorm M 1 (link a ρ (piece s D (U D) y))) :=
  series_moments hr ha hk (x := fun D => (block s D (U D)).entry)
    (fun d => pieces_moderate s d hu) (fun D d => block_local s d (hu D))

theorem retained_moments {U : ℕ → Finset Site} (hu : ∀ D, U D ⊆ box D) :
    Moments id (fun D => entries v.q (box (4*D)))
      (fun D y => testNorm M 1 (retained a ρ D (U D) y)) := by
  have hw := fun D y => ((source v.fixed).positive (box (4*D)) y).le
  refine ((outside_moments hr ha hk).mul hw (piece_moments hr ha hk hu)).mono hw ?_
  intro D y
  rw [abs_of_nonneg (apply_nonneg ..),retained]
  exact (map_mul_le_mul ..).trans (le_abs_self _)

theorem retained_bound (p : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ d, ∀ D, ∀ U ⊆ box D, fee a ρ M p D U ≤ C * stageWeight d D := by
  have he (D : ℕ) := exists_max_image (box D).powerset (fee a ρ M p D)
    ⟨∅,empty_mem_powerset _⟩
  choose U hU hu using he
  obtain ⟨C,hC,d,h⟩ := retained_moments hr ha hk (U := U) (fun D => mem_powerset.mp (hU D)) p
  refine ⟨C,hC,d,fun D W hW => (hu D W (mem_powerset.mpr hW)).trans ?_⟩
  simpa only [abs_of_nonneg (apply_nonneg ..),fee,id] using! h D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
