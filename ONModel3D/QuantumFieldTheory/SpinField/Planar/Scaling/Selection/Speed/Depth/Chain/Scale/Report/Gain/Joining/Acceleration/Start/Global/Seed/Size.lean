module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Rule
import Mathlib.Tactic.Positivity

/-! Estimate a microscopic portion by its own degree before summing over support. The only direction-independent source constant is the base column norm plus one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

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
    (hw : 32^3*θ.val ≤ j.θ.val)
local notation "U" => low Q Δ p
local notation "σ" => 1/(n:ℝ)

open Coupling (mountedGraph)
open Equator.Rigid (normalizedKernel normalizedLaw)
variable {I Z : Type} (r : Atlas.Resolution) (m : ℕ) (hₛ : s = (128*K)⁻¹)
    (S : Finset (Fin (r.count m))) (e : Patch.Mesh M K (r.width m))
    (b : Mark.Book κ) (D : Module.End ℝ (κ → ℝ)) (hf : Fit F)
local notation "J" => Fin (r.count m)
local notation "Y" => Cell (r.width m)
local notation "a₀" => Atlas.number (r.width m)
local notation "σ₀" => 1/((r.width m):ℝ)
local notation "L₀" => Grade.law (normalizedKernel Q) Δ
local notation "W" => Surface.State I Z M (r.width m)
local notation "G₀" => (fun i : ↥S => mountedGraph j g e (a₀ (Subtype.val i)))
local notation "r₀" => (fun _ (w : Local X.F u) => ((s/j.a.val)^Δ)^(Sigma.fst (Subtype.val w)))
open Pressure.Grid.Actual (label)
open Pressure.Convolution (Carried)
variable (x : Cell (r.width m) → low Q Δ p)
local notation "y₀" => label (r.width m)
local notation "S₀" => Surface.State (Cell (r.width m)) Unit M (r.width m)
local notation "part" => portion ht j g he hw r m
local notation "seed" => order ht j g he hw r m e
local notation "T₁" => (fun w : Surface.State (Cell (r.width m)) Unit M (r.width m) =>
  Finset.card (Activation.Label.seen (Prod.fst w)))

open Real (exp)
variable {t : ℝ} {C : ℝ} {l : ℕ} (hx : ‖x‖ ≤ t)

def input := ‖j.sample Δ‖ + 1

theorem input_one : 1 ≤ input j := le_add_of_nonneg_left (norm_nonneg (j.sample Δ))

include hx

theorem column_bound (i : Y) :
    ‖column ht j g he e i hw Δ (x i)‖ ≤ input j*t := by
  have hc := ((columns ht j g he hw).self_of_nhds _ e i).1
  exact (ContinuousLinearMap.le_of_opNorm_le _ hc _).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans hx)
      (zero_le_one.trans (input_one j)))

theorem portion_bound :
    ‖part S e x (y₀ S)‖ ≤ exp 1 * (input j*t)^S.card := by
  let q := fun i : ↥S => column ht j g he e (a₀ i.val) hw Δ (x (a₀ i.val))
  have h₁ (i : ↥S) : ‖q i‖ ≤ input j*t :=
    column_bound ht j g he hw r m e x hx _
  have h₂ : ‖combine (model ht) σ₀ ↥S q‖ ≤ exp 1 * (input j*t)^S.card := by
    refine ((combine (model ht) σ₀ ↥S).le_opNorm q).trans ?_
    have he' : ‖combine (model ht) σ₀ ↥S‖ ≤ exp 1 :=
      (combine_bound ..).trans (Real.exp_le_exp.mpr θ.le_one)
    refine mul_le_mul he' ?_ (prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    simpa only [prod_const,card_univ,Fintype.card_coe] using
      Finset.prod_le_prod₀ (s := (univ : Finset ↥S)) (fun i _ => norm_nonneg (q i)) (fun i _ => h₁ i)
  exact (((load M (r.width m) (y₀ S)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (load_bound ..))).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
