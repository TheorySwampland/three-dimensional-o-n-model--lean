module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Stride
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Extend the energy-three term to arbitrary inputs and observations in the spans of separated words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)
    {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "W" => Spin.label u.spectrum u.seed
local notation "H" => u.read M φ
local notation "χ" => u.charge M

open Critical (Spacing)
open Network.Flow.Mark (inside outside)
variable {d : Spacing} {p₀ l : ℕ} (hp : 0 < p₀) (hl : 0 < l) (hd : d.val^p₀ = (width m:ℝ)^l)

include hp hl hd

theorem inside_component {x : Space J} (hx : x ∈ inside J) (O : Family) (ho : Exterior O) :
    Pole.Component p₀
      (fun n => (d.val^3)^n • view H O ((radial J d^n) x))
      (fun n => row M u φ O ⬝ᵥ wave M u φ d p₀ l n x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact at_ratio M u φ hp hl hd w hw O ho
  | zero =>
    simp only [map_zero,smul_zero,wave,Matrix.mulVec_zero,dotProduct_zero]
    exact Pole.Component.zero p₀
  | add x y _ _ hx hy =>
    simp only [map_add,smul_add,wave_add,dotProduct_add]
    exact hx.add hy
  | smul c x _ hx =>
    have hc := hx.map (LinearMap.mulLeft ℝ c)
    simp only [map_smul,wave_smul,dotProduct_smul,smul_comm (_ : ℝ) c]
    exact hc

theorem observation {O : Space J →ₗ[J] J} (ho : O ∈ outside H) :
    ∃ z : I₃ → J, ∀ x ∈ inside J, Pole.Component p₀
      (fun n => (d.val^3)^n • O ((radial J d^n) x))
      (fun n => z ⬝ᵥ wave M u φ d p₀ l n x) := by
  induction ho using Submodule.span_induction with
  | mem O ho =>
    obtain ⟨w,hw,rfl⟩ := ho
    exact ⟨row M u φ w,fun _ hx => inside_component M u φ hp hl hd hx w hw⟩
  | zero =>
    refine ⟨0,fun x _ => ?_⟩
    simp only [LinearMap.zero_apply,smul_zero,zero_dotProduct]
    exact Pole.Component.zero p₀
  | add f g _ _ hf hg =>
    obtain ⟨z,hz⟩ := hf
    obtain ⟨w,hw⟩ := hg
    refine ⟨z+w,fun x hx => ?_⟩
    simp only [LinearMap.add_apply,smul_add,add_dotProduct]
    exact (hz _ hx).add (hw _ hx)
  | smul c f _ hf =>
    obtain ⟨z,hz⟩ := hf
    refine ⟨c • z,fun x hx => ?_⟩
    simp only [LinearMap.smul_apply,smul_dotProduct,smul_comm (_ : ℝ) c]
    exact (hz _ hx).map (LinearMap.mulLeft ℝ c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
