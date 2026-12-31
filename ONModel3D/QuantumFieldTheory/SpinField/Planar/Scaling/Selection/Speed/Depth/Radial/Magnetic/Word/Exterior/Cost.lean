module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Series

/-! The arc density has polynomial moments for any family of
finite-region factors supported on the input window. This applies
also to a retained subfamily after deleting interactions. -/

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

open Magnetic.Word.Density (Moments)
abbrev sheet (D : ℕ) (A : Type) := ↥(box (4*D)) → A

theorem observed_moments {x : ℕ → regular v.fixed} (hx : Moderate x)
    (hs : ∀ D, Supported (box (4*D)) (x D)) :
    Moments id (fun D => entries v.q (box (4*D)))
      (fun D y => Exterior.value v (box (4*D)) y (x D)) := by
  have ht := Tame.local_bound (v := v) hx hs
  intro p
  have hp : 2 ≤ p+2 := by omega
  obtain ⟨C,hC,d,h⟩ := ht 0 (p+2) hp
  refine ⟨1+C^(p+2),by positivity,d*(p+2),fun D => ?_⟩
  let a := fun y => Exterior.value v (box (4*D)) y (x D)
  have h₀ (y) : |a y|^p ≤ 1+|a y|^(p+2) := by
    rcases le_total |a y| 1 with h₁|h₁
    · exact (pow_le_one₀ (abs_nonneg _) h₁).trans (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ h₁ (by omega : p ≤ p+2)).trans (le_add_of_nonneg_left zero_le_one)
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h₀ y)
    ((source v.fixed).positive _ y).le).trans ?_
  simp only [mul_add (entries v.q _ _),mul_one,sum_add_distrib,Meet.Reading.total,a]
  rw [value_moment (v := v) (hs D) (by omega),add_mul,one_mul]
  refine add_le_add (weight_one ..) ?_
  rw [show stageWeight (d*(p+2)) (id D) = stageWeight d (id D)^(p+2) from pow_mul _ _ _,
    ← mul_pow]
  exact pow_le_pow_left₀ (moment_nonneg ..) ((Letter.Center.Test.lp_le hp _).trans (h D)) _

include hr ha hk

theorem series_moments {x : ℕ → (Fin r →₀ ℕ) → regular v.fixed}
    (hx : ∀ d, Moderate (fun D => x D d))
    (hs : ∀ D d, Supported (box (4*D)) (x D d)) :
    Moments id (fun D => entries v.q (box (4*D)))
      (fun D y => testNorm M 1 (link a ρ (visible v (box (4*D)) (x D) y))) := by
  have hw := fun D y => ((source v.fixed).positive (box (4*D)) y).le
  have h₁ := fun D => Meet.Reading.total v.q (box (4*D))
  refine Density.Moments.series hw h₁ fun k hₖ => ?_
  obtain ⟨c,hc⟩ := coordinates hr ha hk k hₖ
  simp only [hc,visible_coeff]
  exact Density.Moments.sum hw h₁ (s := Jet.box (Fin r) M)
    (F := fun d D y => c d * Exterior.value v (box (4*D)) y (x D d))
    (fun d _ => (Density.Moments.constant h₁ (c d)).mul hw
      (observed_moments (v := v) (hx d) (fun D => hs D d)))

theorem outside_moments :
    Moments id (fun D => entries v.q (box (4*D)))
      (fun D y => testNorm M 1 (link a ρ (outside s D y))) :=
  series_moments hr ha hk (x := fun D d => outer s d D)
    (outer_moderate s) (fun D d => (outer_local s d D).mono sdiff_subset)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
