module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Arc

/-! One density on the entire input box suffices for every
bounded probe in the smaller window. The inverse coordinate map
and the same real arc are applied to both factors. -/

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

section
variable (a ρ)

def multiplier (D : ℕ) (y : ↥(box (4*D)) → A) :=
  link a ρ (outside s D y) * link a ρ (inside s D y)

def integrate (D : ℕ) (f : (↥(box (2*D)) → A) → ℝ) :=
  ∑ y, PowerSeries.C (entries v.q (box (4*D)) y * f (project
    (Cut.box_subset (by omega : 2*D ≤ 4*D)) y)) * multiplier a ρ D y

def error (k D : ℕ) (f : (↥(box (2*D)) → A) → ℝ) :=
  PowerSeries.coeff k (ρ (scalar (Seed.source a) f)) - PowerSeries.coeff k (integrate a ρ D f)
end

include hr in
theorem integrate_eq (D : ℕ) (f : (↥(box (2*D)) → A) → ℝ) :
    integrate a ρ D f = link a ρ
      (readout s D (fun y => Exterior.value v (box (4*D)) y (cylinder v.fixed f))) := by
  rw [integrate,readout,map_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : Exterior.value v (box (4*D)) y (cylinder v.fixed f) =
      f (project (Cut.box_subset (by omega : 2*D ≤ 4*D)) y) :=
    (source v.fixed).average_expand _ _ _
  rw [map_mul (link a ρ),map_mul (link a ρ),link_real hr,he]
  rfl

include hr ha hk

theorem moving (k : ℕ) (hₖ : k ≤ M) (h : Protect v)
    (f : ∀ D, (↥(box (2*D)) → A) → ℝ) (hf : ∀ D y, |f D y| ≤ 1) :
    Fast (fun D => error a ρ k D (f D)) := by
  let x := fun D => cylinder v.fixed (f D)
  have hx : Moderate x := fun p _ => ⟨0,1,zero_le_one,.of_forall fun D => by
    rw [stageWeight,pow_zero,mul_one]
    exact Density.cylinder_moment _ (hf D)⟩
  have hs (D) : Supported (box (2*D)) (x D) := (source v.fixed).localize_expand le_rfl _
  have hu := Tame.local_bound (v := v) hx hs
  let F := fun D => reading s.dynamics.Q (embed (x D))
  let G := fun D => readout s D (fun y => Exterior.value v (box (4*D)) y (x D))
  have hg (d) : Fast (fun D => coeff d (F D) - coeff d (G D)) := by
    simp only [F,reading,value_embed]
    exact finite_error s d h hu hs
  refine (along hr ha hk hg k hₖ).mono (.of_forall fun D => ?_)
  rw [error,integrate_eq hr,Seed.marginal a (f D) (x D)
    (Meet.Terminal.evaluate_word v.q _ _),link_apply (a := a) (ρ := ρ) (F D)]

theorem uniform (k : ℕ) (hₖ : k ≤ M) (h : Protect v) (p : ℕ) :
    ∀ᶠ D in atTop, ∀ f : (↥(box (2*D)) → A) → ℝ, (∀ y, |f y| ≤ 1) →
      stageWeight p D * |error a ρ k D f| ≤ 1 := by
  by_contra hbad
  let bad := fun D (f : (↥(box (2*D)) → A) → ℝ) =>
    (∀ y, |f y| ≤ 1) ∧ ¬ stageWeight p D * |error a ρ k D f| ≤ 1
  let x := fun D => if he : ∃ f, bad D f then he.choose else 0
  have hx (D) : ∀ y, |x D y| ≤ 1 := by
    unfold x
    split
    · exact (Exists.choose_spec ‹∃ f, bad D f›).1
    simp
  apply hbad
  filter_upwards [moving hr ha hk k hₖ h x hx p] with D hD f hf
  by_contra hn
  have he : ∃ f, bad D f := ⟨f,hf,hn⟩
  rw [show x D = he.choose from dite_eq_left he] at hD
  exact he.choose_spec.2 hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
