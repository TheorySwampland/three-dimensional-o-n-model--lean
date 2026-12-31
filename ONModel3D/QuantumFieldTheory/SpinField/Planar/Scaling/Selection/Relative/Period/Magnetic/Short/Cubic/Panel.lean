module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Row
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two template banks give explicit matrices on the three-energy layer. Their direct readings have the projected critical component even for nonintegral ratios. -/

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

open Network.Flow
open Network.Flow.Mark (inside)
variable {κ ι : Type} [Fintype κ] [Fintype ι] (F : Network.Flow.Frame κ)

def bank : Matrix κ I₃ J :=
  Matrix.of fun i => ∑ j, algebraMap ℝ J (F.ends.left i j) •
    row M u φ (F.topWord j Network.Flow.Frame.unit.2)

variable {F} {p₀ l : ℕ} (hf : Fit F) (hp : 0 < p₀) (hl : 0 < l)
    (hd : F.ratio.val^p₀ = (width m:ℝ)^l)

include hf in
omit [Fintype ι] in
theorem fill_inside (x : κ → J) : Mark.fill (Mark.column F J) x ∈ inside J := by
  rw [Mark.fill_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  unfold Mark.column
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_,⟨F.lowWord_plain j,Mark.clear_center (hf.inner j) hf.pos⟩,rfl⟩

include hf hp hl hd in
theorem panel_component {x : Space J} (hx : x ∈ inside J) :
    Pole.Component p₀
      (fun n => (F.ratio.val^3)^n • Mark.top F H ((radial J F.ratio^n) x))
      (fun n => bank M u φ F *ᵥ wave M u φ F.ratio p₀ l n x) := by
  apply Pole.component_pi
  intro i
  let e (j : Fin F.ends.count) := algebraMap ℝ J (F.ends.left i j)
  let O (j : Fin F.ends.count) := F.topWord j Network.Flow.Frame.unit.2
  let y (j : Fin F.ends.count) (n : ℕ) := e j *
    ((F.ratio.val^3)^n • view H (O j) ((radial J F.ratio^n) x))
  let c (j : Fin F.ends.count) (n : ℕ) := e j *
    (row M u φ (O j) ⬝ᵥ wave M u φ F.ratio p₀ l n x)
  have hh : Pole.Component p₀ (fun n => ∑ j, y j n) (fun n => ∑ j, c j n) :=
    Pole.component_sum (s := univ) (x := y) (c := c) fun j _ =>
      (inside_component M u φ hp hl hd hx (O j) (Mark.exterior_top hf j)).map
        (LinearMap.mulLeft ℝ (e j))
  simp only [Mark.top,LinearMap.pi_apply,Mark.row,Pi.smul_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.smul_sum,Matrix.mulVec,bank,Matrix.of_apply,
    dotProduct,Finset.sum_apply,sum_mul]
  simp only [y,c,e,O,mul_smul_comm,dotProduct,mul_sum] at hh
  convert hh using 2
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_assoc _ _ _

variable {D : Module.End J (κ → J)} (hD : ∀ y, Mark.gram F (u.read M φ) (D y) = y)
    (P : Matrix ι κ J) (R₀ : Matrix κ ι J)
local notation "C₀" => Mark.panel (J := J) F (u.read M φ) D hD
local notation "C₁" => Mark.Chain.weighted (Mark.panel (J := J) F (u.read M φ) D hD) (algebraMap ℝ J (F.ratio.val^3))

set_option maxHeartbeats 800000 in
include hf hp hl hd in
theorem panel_capture (x : κ → J)
    (hs : ∀ n, R₀ *ᵥ P *ᵥ (C₀).row ((C₀).F x) n = (C₀).row ((C₀).F x) n) :
    Pole.Capture (C₁) R₀ P p₀ x
      (fun n => P *ᵥ bank M u φ F *ᵥ wave M u φ F.ratio p₀ l n ((C₀).F x)) := by
  constructor
  · intro n
    have he : (C₁).row ((C₁).F x) n =
        (algebraMap ℝ J (F.ratio.val^3))^n • (C₀).row ((C₀).F x) n := by
      rw [Mark.Chain.row,Mark.Chain.weighted_power,map_smul]
      rfl
    rw [he,Matrix.mulVec_smul,Matrix.mulVec_smul,hs]
  have hc := (panel_component M u φ hf hp hl hd (fill_inside hf x)).map
    (P.mulVecLin.restrictScalars ℝ)
  have he (n : ℕ) : Pole.direct (C₁) (Pole.row (C₁) P) ((C₁).F x) n =
      P *ᵥ ((F.ratio.val^3)^n • Mark.top F H ((radial J F.ratio^n) ((C₀).F x))) := by
    rw [Pole.direct,Mark.Chain.weighted_power,← map_pow,map_smul,algebraMap_smul]
    change (F.ratio.val^3)^n • (P *ᵥ Mark.top F H ((radial J F.ratio^n) ((C₀).F x))) = _
    rw [Matrix.mulVec_smul]
  rw [funext he]
  exact hc.critical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
