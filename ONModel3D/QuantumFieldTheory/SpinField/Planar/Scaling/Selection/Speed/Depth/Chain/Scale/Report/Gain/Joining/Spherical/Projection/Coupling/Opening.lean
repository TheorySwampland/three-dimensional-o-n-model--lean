module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Cost
import Mathlib.Tactic.Positivity

/-! The initial norm is bounded uniformly on every support size and every resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic
open Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open scoped Classical Topology
open Filter

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {K u s C ε : ℝ} {ρ : Spacing} {n : ℕ} {v : Atlas.Space}

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "i₀" => Orientation.choose i

open Pressure.Grid (canvas put Body)
open Finset

variable (δ : ℝ) {a : ℝ} (ha : 0 ≤ a)

def startPrice := max (‖j.ordinary Δ‖+1) (‖j.sample Δ‖+1)

theorem start_price : 0 < startPrice j :=
  lt_of_lt_of_le (by positivity) (le_max_left ..)

private theorem below {V : Type} [NormedAddCommGroup V]
    {f : ℝ → V} {x r : ℝ} (ht : ContinuousAt f x) (h : ‖f x‖ < r) :
    ∀ᶠ z in 𝓝 x, ‖f z‖ ≤ r :=
  ht.tendsto.norm.eventually_le_const h

theorem start_near : ∀ᶠ z in 𝓝 Δ, ‖j.ordinary z‖ ≤ startPrice j := by
  exact below (f := j.ordinary) j.ordinary_analytic.continuousAt ((lt_add_one _).trans_le (le_max_left ..))

theorem initial_bound (hv : Visible j g he δ) (ho : ‖j.ordinary δ‖ ≤ startPrice j) :
    ‖initial j g he l i δ‖ ≤ startPrice j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (start_price j).le fun x => ?_
  rw [initial_apply]
  refine Carrier.estimate _ ((j.ordinary δ).le_of_opNorm_le ho x) ?_ ?_
  · change ‖Reflected.side i (j.picture g he l i₀ δ x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (j.picture g he l i₀ δ).le_of_opNorm_le
      ((hv.cost n l i₀).trans (le_max_right ..)) x
  change ‖(0:N Graph)‖ ≤ _
  rw [norm_zero]
  exact mul_nonneg (start_price j).le (norm_nonneg _)

private theorem bound_one {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : Canvas ι) (x : ↥(d.space ℝ (fun _ => V))) {r : ℝ} (hr : 0 ≤ r)
    (h₁ : ∀ i, ‖d.atSet ℝ (fun _ => V) {i} x‖ ≤ r)
    (hm : ∀ T, (∀ i, T ≠ {i}) → d.atSet ℝ (fun _ => V) T x = 0) :
    ‖x‖ ≤ r := by
  refine (d.family ℝ (fun _ => V)).bound _ _ hr fun i => ?_
  change ∑ T ∈ d.live with i ∈ T, ‖d.atSet ℝ (fun _ => V) T x‖ ≤ _
  have hh : ({i} : Finset _) ∈ d.live.filter (fun T => i ∈ T) :=
    mem_filter.mpr ⟨d.point i,mem_singleton_self _⟩
  rw [sum_eq_single_of_mem {i} hh]
  · exact h₁ i
  intro T ht hn
  have h : ∀ y, T ≠ {y} := by
    rintro y rfl
    exact hn (by rw [mem_singleton.mp (mem_filter.mp ht).2])
  rw [hm T h,norm_zero]

theorem start_bound (hv : Visible j g he δ) (ho : ‖j.ordinary δ‖ ≤ startPrice j) :
    ‖start j g he l δ ha‖ ≤ startPrice j := by
  have hp : 0 ≤ startPrice j := (start_price j).le
  refine ContinuousLinearMap.opNorm_le_bound _ hp fun x =>
    bound_one (canvas n ha) _ (mul_nonneg hp (norm_nonneg _)) (fun i => ?_)
      (fun _ => start_many j g he l δ ha x)
  rw [start_single]
  exact ((initial j g he l i δ).le_of_opNorm_le (initial_bound j g he l i δ hv ho) _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling
end
