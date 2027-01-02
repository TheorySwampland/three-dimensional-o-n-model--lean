module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Sample
import Mathlib.Tactic.Positivity

/-! Read the same complete real observable on all finitely many nodes and all unit input directions. Extract the marked coefficient on each true exterior test, with unrestricted choices of the two insertion radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open WordJet PowerSeries
open Actual.Ancestor
open Actual.Reverse (Test)
open Actual.Overlap

variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {n k : ℕ} {x : ℕ → X} {ξ : X} {a u b : ℕ}

open Actual.Overlap.Neighbor (index panel turn reset)
open Actual.Overlap (Pushed)
open Actual.Ancestor.Shift.Scale (Rapid radius)
open Residual (on_slice scale_slice time_limit)
open Actual.Reverse (Cost)
open Actual.Update (average)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)

local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "G₁" => left p j x y n
local notation "G₂" => right p j x y n
local notation "L₀" => law p j

variable {α : ℕ → ℝ} {K : ℕ}

open Evaluation (covariance field reading rawRow firstSample secondSample velocity)
open Actual.Reverse (lift)
open Center (observe)
open Exact (Local)
open Actual.Update (Layers)

local notation "u₁" => first p d j x y n
local notation "u₂" => second p d j x y n
local notation "ξ₀" => coefficient p j x
local notation "Z₀" => (fun s => q₂ (s,0))

open Exact (Local)
open Residual (absorb_nat)
variable {U V : Time → Layers A} {C : ℕ}

open Actual.Overlap.Interpolation (uniform price)
open Evaluation (position velocity_scale formal)
open WordJet (Direction)
local notation "ι₁" => fun s => (min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "ι₂" => fun s => (min_le_right (S (j s)) (S (Neighbor.next j s)))

section

def Sample (j : ℕ → ℕ) (α y : ℕ → ℝ) (k n C : ℕ) (i : I) (s : ℕ) (x : X) : Prop :=
  ∀ a ≤ radius α C s, ∃ h : a ≤ Neighbor.panel S j s, ∀ {u v : ℕ} (hu : u ≤ a) (hv : v ≤ a),
    window α s^2 ≤ (u:ℝ) → window α s^2 ≤ (v:ℝ) →
    ∀ f : Test A a, (∀ z, |f z| ≤ 1) →
      |firstSample p d n (j s) (h.trans (min_le_left ..)) hu f i x (y s^16) -
        secondSample p d n (j s) (h.trans (min_le_right ..)) hv f i x (y s^16)| ≤ y s^k

theorem at_nodes [l.NeBot] (hp : p.Certified) (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Pushed l y j v.interior p.R p.F)
    (ha : PositiveScale l α) (hfast : Rapid l α y)
    (hroom : window y =o[l] fun s => (lower α s:ℝ))
    (hn : K+29 ≤ n) (i : I) (C : ℕ) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ∀ r ∈ range ((2*n)^2+1),
      Sample p d j α y K n C i s ((step ((2*n)^2)*r) • x) := by
  refine Overlap.Interpolation.uniform (fun x hx => (eventually_all_finset _).mpr fun r hr₀ => ?_)
  exact samples p d hp hj hj' hy hr hr' hpush ha hfast hroom
    (hx.mono fun _ h => node h hr₀) hn i C

omit [FiniteDimensional ℝ X] in
theorem first_scale (s n : ℕ) (h : a ≤ S s) (hu : u ≤ a)
    (f : Test A a) (i : I) (x : X) (t c : ℝ) :
    firstSample p d n s h hu f i (c • x) t =
      firstSample p d n s h hu f i x (t*c) := by
  rw [firstSample,firstSample,smul_smul]

theorem second_scale (s n : ℕ) (h : a ≤ S (s+1)) (hu : u ≤ a)
    (f : Test A a) (i : I) (x : X) (t c : ℝ) :
    secondSample p d n s h hu f i (c • x) t =
      secondSample p d n s h hu f i x (t*c) := by
  rw [secondSample,secondSample,velocity_scale,position]

end

section

def error (s : ℕ) (h : a ≤ S s) (h' : a ≤ S (s+1)) (hu : u ≤ a) (hb : b ≤ a)
    (f : Test A a) (x ξ : X) :=
  Insert.after hκ p.lower p.F (d.columnAt ξ) s x (p.R s) h hu f -
    Lag.pull B.toBasis (reparam p s)
      (fun i => formal hκ p.lower p.F (d.columnAt (B i)) (s+1) (p.R (s+1)) h' hb f)
      x ξ

set_option maxHeartbeats 1800000 in
theorem coefficient_bound {s C r₀ : ℕ} (i : I) (x : X) (hp : 0 < y s)
    (hn : k < n) (hr₀ : r₀ ≤ k)
    (hc : ∀ r ∈ range ((2*n)^2+1), Sample p d j α y K n C i s ((step ((2*n)^2)*r) • x))
    {ε : ℝ} (hprice : Overlap.Interpolation.price (2*n) r₀ * y s^K ≤ (y s^16*step ((2*n)^2))^r₀ * ε)
    (h : a ≤ S₀ s) (ha : a ≤ radius α C s) (hu : u ≤ a) (hb : b ≤ a)
    (hu' : window α s^2 ≤ (u:ℝ)) (hb' : window α s^2 ≤ (b:ℝ))
    (f : Test A a) (hf : ∀ z, |f z| ≤ 1) :
    |coeff r₀ (error p d (j s) (h.trans (π₁ s)) (h.trans (π₂ s)) hu hb f x (B i))| ≤ ε := by
  have hm : r₀ ≤ (2*n)^2 :=
    (show r₀ ≤ 2*n by omega).trans (by rw [sq]; exact Nat.le_mul_self _)
  refine (Evaluation.first_fit p d hn (j s) (h.trans (π₁ s)) hu f i x).estimate
    (Evaluation.second_fit p d hn (j s) (h.trans (π₂ s)) hb f i x) hr₀ hm
    (mul_pos (pow_pos hp _) (step_pos _)) ?_ hprice
  intro r hr
  obtain ⟨_,ht⟩ := hc r (mem_range_succ_iff.mpr hr) a ha
  have he := ht hu hb hu' hb' f hf
  rw [first_scale,second_scale,← mul_assoc] at he
  exact he

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
