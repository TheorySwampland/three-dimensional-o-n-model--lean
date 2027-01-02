module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Principal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniformly over all chart widths, the measured singleton differs
from the base letter by at most the change of the analytic seed.
The discount and both physical orientations are contractions. -/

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

variable {k : ℕ} {r δ : ℝ}

theorem seed_near (hr : 0 < r) : ∀ᶠ x in 𝓝 Δ, ‖j.sample Δ - j.sample x‖ ≤ r := by
  filter_upwards [Metric.tendsto_nhds.mp j.analytic.continuousAt.tendsto r hr] with x hx
  rw [dist_comm,dist_eq_norm] at hx
  exact hx.le

theorem seed_contraction (j₁ : Registration.Arm.Geometry M K) (hK : K = 4*M.radius)
    (i : Cell n) (x : Y) :
    ‖Spherical.Projection.Carrier.total (Coupling.initial j j₁ hK g i Δ (x i)) -
      Spherical.Projection.Carrier.total (Coupling.initial j j₁ hK g i δ (x i))‖ ≤
    ‖j.sample Δ-j.sample δ‖*‖x‖ := by
  let y := Orientation.choose i
  let a := Registration.Arm.Anchor.cell y
  let m := j.mount j₁ hK g
  have he : j.picture j₁ hK g y Δ (x i) - j.picture j₁ hK g y δ (x i) =
      m.offer a ((j.sample Δ - j.sample δ) (x i)) := by
    rw [_root_.sub_apply,map_sub]
    rfl
  rw [Coupling.initial_total,Coupling.initial_total,← map_sub,LinearIsometryEquiv.norm_map,he]
  refine ((m.offer a).le_of_opNorm_le (m.contract a) _).trans ?_
  rw [one_mul]
  exact ((j.sample Δ-j.sample δ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (j.sample Δ-j.sample δ).opNorm_nonneg)

theorem seed_change (j₁ : Registration.Arm.Geometry M K) (hK : K = 4*M.radius)
    (i : Cell n) (x : Y) (hx : ‖x‖ ≤ r) (h : ‖j.sample Δ-j.sample δ‖ ≤ r) :
    ‖Coupling.Letter.discount k • Spherical.Projection.Carrier.total (Coupling.initial j j₁ hK g i Δ (x i)) -
      Coupling.Letter.discount k • Spherical.Projection.Carrier.total (Coupling.initial j j₁ hK g i δ (x i))‖ ≤
      r^2 := by
  have hc : 0 ≤ Coupling.Letter.discount k := (Real.exp_pos _).le
  have hu : Coupling.Letter.discount k ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc,sq]
  refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
  exact (seed_contraction j g j₁ hK i x).trans
    (mul_le_mul h hx (norm_nonneg x) ((norm_nonneg x).trans hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
