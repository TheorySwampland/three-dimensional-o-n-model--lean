module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Arc
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! First change coordinates by the actual inverse of the packet
detector. On the admissible arc each required coefficient of this
map is a fixed finite linear combination of the input coefficients. -/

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

def link (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (ρ : MvPowerSeries (Fin r) ℝ →+* Direction) : R →+* Direction :=
  ρ.comp (substAlgHom (hasSubst_of_constantCoeff_zero a.centered)).toRingHom

theorem link_apply (p : R) : link a ρ p = ρ (subst a.inverse p) := by
  exact congrArg ρ (substAlgHom_apply (hasSubst_of_constantCoeff_zero a.centered) p)

theorem link_real (hr : Realizes ρ φ) (c : ℝ) : link a ρ (C c) = PowerSeries.C c := by
  exact (congrArg ρ ((substAlgHom (hasSubst_of_constantCoeff_zero a.centered)).commutes c)).trans (hr.constant c)

theorem link_zero (hr : Realizes ρ φ) (ha : IsLocalHom φ) (p : R) :
    PowerSeries.constantCoeff (link a ρ p) = constantCoeff p := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,link_apply,hr.initial ha,
    Letter.Period.subst_constant a.centered]

variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
include hr ha hk

theorem coordinates (k : ℕ) (hₖ : k ≤ M) :
    ∃ c : (Fin r →₀ ℕ) → ℝ, ∀ p, PowerSeries.coeff k (link a ρ p) =
      ∑ d ∈ Jet.box (Fin r) M, c d * coeff d p := by
  obtain ⟨U,hU⟩ := Seed.coordinate hr ha hk k hₖ
  refine ⟨fun d => U (∏ i, a.eval M (X i) ^ d i),fun p => ?_⟩
  rw [link_apply,← hU,← Letter.Period.atRoot_apply a.centered,← StationaryCoordinates.eval,
    read_box (a.eval M) (a.eval_tail M),map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem along {F G : ℕ → R} (h : ∀ d, Fast (fun D => coeff d (F D) - coeff d (G D)))
    (k : ℕ) (hₖ : k ≤ M) :
    Fast (fun D => PowerSeries.coeff k (link a ρ (F D)) - PowerSeries.coeff k (link a ρ (G D))) := by
  obtain ⟨c,hc⟩ := coordinates hr ha hk k hₖ
  simp only [hc,← sum_sub_distrib,← mul_sub]
  exact Fast.sum (s := Jet.box (Fin r) M)
    (F := fun d D => c d * (coeff d (F D) - coeff d (G D))) (fun d _ => (h d).scale (c d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
