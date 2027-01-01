module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Result
import Mathlib.Tactic.Positivity

/-! Return to the original indices of the common solution after
bootstrapping on the finite strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}


open Residual (on_slice slot time_limit)
open Actual.Stream (Data Match correction)
open Offset
open Real (exp)
open NonGaussian

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {k j n B : ℕ} {g : Filter ℕ} {Z : ℕ → ℕ → Letters A}
    {R a : ℕ → ℕ} {x : ℕ → X}

open Jet (Fields Laws Solvers Series)
open Word.Arm (Sampling)

variable {hz : ∀ s i, Lower (Z s i) κ} {hz' : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {b : Solvers Z S X}
    {Y : Fields X Z} {G : Laws A X S} {ρ : ℝ} {hν : IsFreeBoundaryState betaChi ν}


open Asymptotics
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Update.Ring (Step)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem recover (h : Series g R β hc hκ hz hz' D hN hs u b ρ Y G)
    (hx : Placement.Point l g y R a p q Z D x)
    (hd : Data ν δ hc β r μ hκ l y hp hq hh V D hN (S := S ∘ a) (fun s => hs (a s)))
    (hm : Match l y hh (S ∘ a) V H (correction hκ hq p (S ∘ a))
      (Placement.row G R a y x n) (order j) k) (hj : j ≤ n)
    (hg : ∀ n, Integrability.Strong g R (fun s => 2*R s+1) Z (fun s x i => G s x n i))
    (hm' : 0 < m) (hr : Update.Ring.Physical ν η)
    (hS : ∀ᶠ s in g, Real.exp (2*R s) ≤ 1+(S s:ℝ))
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (Z s i) (Z s (i+1)) η)
    (he : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (Z s i) (Z s (i+1)) (display hν).choose) :
    Stable 1 l (length y) (fun s => R (a s)) (fun s => Z (a s)) j
      (fun s => Polynomial.row (G (a s) (x s)) n (y s^8)) := by
  have hl : (fun s => (length y s:ℝ)) =O[l] window y := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hx.scale.large,length_bound hx.scale] with s hs hu
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (zero_le_one.trans hs)]
    exact hu
  have hw : Frame l (length y) (fun s => R (a s)) (S ∘ a)
      (fun s => Z (a s)) hκ hc hν η := by
    refine ⟨length_top hx.scale,hl.trans_isLittleO hx.room,hx.tends.eventually hS,
      fun s => hz (a s),fun s => hz' (a s),hm',hr,?_⟩
    filter_upwards [hx.tends.eventually ht,hx.tends.eventually he] with s ht he i hi
    exact ⟨ht i hi,he i hi⟩
  exact iteration hw (pull_series h hx.tends) (fun n => pull_strong (hg n) hx.tends) hx.small
    (clock hx.scale) hj (pin hw hx hd hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
