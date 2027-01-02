module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer the component bounds centered at the base dimension to
the actual dimension, once, before iterating the layer maps. -/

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

open Filter
open scoped Topology

namespace Config

theorem remainder {W₀ δ : ℝ} (hd : 0 < δ) (hw : 0 ≤ W₀)
    (ht : ‖j.sample Δ - j.sample t.δ‖ ≤ δ)
    (hs : ∀ i ∈ active n z.width z.ha, Separate (f i))
    (hl : ∀ i ∈ active n z.width z.ha, Depends i (f i))
    (h₁ : ∀ r, δ ≤ r → r ≤ 5*R → ∀ i : Cell n, ∀ x : Y, ‖x‖ ≤ r →
      ‖f {i} x - Coupling.Letter.discount z.k •
        Spherical.Projection.Carrier.total (Coupling.initial j (g₁) (g₂) g i Δ (x i))‖ ≤ (W₀*r)^2)
    (h₂ : ∀ r, δ ≤ r → r ≤ 5*R → ∀ i ∈ active n z.width z.ha, 2 ≤ i.card →
      ∀ x : Y, ‖x‖ ≤ r → ‖f i x‖ ≤ (W₀*r)^i.card) :
    Entry.Small z.ha (f₁) (W₀+1) δ R := by
  refine q.small_residual j g f hs hl ?_ ?_
  · intro r hr hu i x hx
    have h := hd.trans_le hr
    have h₀ := seed_change (k := z.k) j g (g₁) (g₂) i x hx (ht.trans hr)
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <|
      (add_le_add (h₁ r hr hu i x hx) h₀).trans ?_
    rw [add_mul,one_mul,add_sq]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  intro r hr hu i hi hcard x hx
  have h := hd.trans_le hr
  refine (h₂ r hr hu i hi hcard x hx).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h.le) _

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
