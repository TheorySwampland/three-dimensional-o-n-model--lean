module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Basis
import Mathlib.Tactic.Module

/-! The residual on a live support subtracts precisely the discounted
microscopic letter there, and subtracts zero on all larger components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Finset Network Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (Step allowance)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}
    {R C₁ L C₀ : ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "W" => Carrier.Common E
local notation "S" => Coupling.sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Registration.Patch.sizeFee F book θ C M
local notation "σ₀" => Coupling.spin (F' := X.F) (u := u)

open Footprint (SeedPair)
open Pressure.Geometry (active)
open Grid.Local (Separate Depends)

variable {μ : ℝ} {kit : Atlas.Column.Kit X.F u Δ η}
    {a : Atlas.Column.Selected X kit} (j : SeedPair M sp a μ)
    {z : Plan M b R C₁ L} (q : Config X sp M K s t v m C₀ z)
    (g : Registration.Patch.Mesh M K n)
    (f : Finset (Cell n) → (Cell n → low Q Δ p) → N Graph)

local notation "g₁" => q.w.configured.geometry
local notation "g₂" => q.w.configured.size
local notation "J₁" => Coupling.start j (g₁) (g₂) g t.δ z.ha
local notation "L₁" => Entry.principal z.ha b z.p z.k (J₁)
local notation "f₁" => Entry.residual f z.ha b z.p z.k (J₁)
local notation "Y" => (Cell n → low Q Δ p)

namespace Config

theorem principal_single (i : Cell n) (x : Y) :
    (L₁) {i} x = Coupling.Letter.discount z.k •
      Spherical.Projection.Carrier.total (Coupling.initial j (g₁) (g₂) g i t.δ (x i)) := by
  have he : Price.weight b z.p (4*z.k) ({i} : Finset (Cell n)).card =
      Real.exp (4*z.k:ℝ) := by
    rw [card_singleton,Price.weight,Price.extra,
      ite_eq_right (by decide : ¬(2:ℕ) ≤ 1),Nat.cast_one,mul_one,mul_one]
  rw [Entry.principal_apply,Record.coordinate,Coupling.start_single,he,
    Coupling.Letter.discount,Real.exp_neg]

theorem principal_many {i : Finset (Cell n)} (hi : ∀ j, i ≠ {j}) (x : Y) :
    (L₁) i x = 0 := by
  rw [Entry.principal_apply,Record.coordinate,
    Coupling.start_many j (g₁) (g₂) g t.δ z.ha x hi,map_zero,smul_zero]

theorem depends_principal (i : Finset (Cell n)) : Depends i ((L₁) i) := by
  intro x y hxy
  by_cases hh : ∃ k, i = {k}
  · obtain ⟨k,rfl⟩ := hh
    rw [q.principal_single j g,q.principal_single j g,hxy (mem_singleton_self k)]
  rw [q.principal_many j g (not_exists.mp hh),q.principal_many j g (not_exists.mp hh)]

theorem small_residual {W₀ δ : ℝ}
    (hs : ∀ i ∈ active n z.width z.ha, Separate (f i))
    (hd : ∀ i ∈ active n z.width z.ha, Depends i (f i))
    (h₁ : ∀ r, δ ≤ r → r ≤ 5*R → ∀ i : Cell n, ∀ x : Y, ‖x‖ ≤ r →
      ‖f {i} x - Coupling.Letter.discount z.k •
        Spherical.Projection.Carrier.total (Coupling.initial j (g₁) (g₂) g i t.δ (x i))‖ ≤ (W₀*r)^2)
    (h₂ : ∀ r, δ ≤ r → r ≤ 5*R → ∀ i ∈ active n z.width z.ha, 2 ≤ i.card →
      ∀ x : Y, ‖x‖ ≤ r → ‖f i x‖ ≤ (W₀*r)^i.card) :
    Entry.Small z.ha (f₁) W₀ δ R := by
  have hf (i : Finset (Cell n)) (hi : i ∈ active n z.width z.ha) :
      Separate ((f₁) i) := by
    intro x a y l
    simp only [Entry.residual,hs i hi x a y l,map_add,map_smul]
    module
  refine ⟨hf,fun i hi x y hxy => ?_,fun i hi => (hf i hi).smooth,fun r hr hu i hi x hx => ?_⟩
  · rw [Entry.residual,Entry.residual,hd i hi x y hxy,q.depends_principal j g i x y hxy]
  by_cases hh : ∃ k, i = {k}
  · obtain ⟨k,rfl⟩ := hh
    rw [Entry.residual,q.principal_single j g,card_singleton,max_eq_left (by decide : 1 ≤ (2:ℕ))]
    exact h₁ r hr hu k x hx
  have hp : 0 < i.card := card_pos.mpr (Geometry.active_connected i hi).1
  have ht : 2 ≤ i.card := by
    have hz : i.card ≠ 1 := fun h => hh (card_eq_one.mp h)
    omega
  rw [Entry.residual,q.principal_many j g (not_exists.mp hh),sub_zero,max_eq_right ht]
  exact h₂ r hr hu i hi ht x hx

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
