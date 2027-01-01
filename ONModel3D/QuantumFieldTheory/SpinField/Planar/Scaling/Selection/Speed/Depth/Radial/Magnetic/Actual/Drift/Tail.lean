module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Operation
import Mathlib.Tactic.Positivity

/-! Pay for the high powers only on displaced tests, without a
price proportional to a power of the distance to the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

variable {l : Filter ℕ} {L R S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    {V W : ∀ s, ℕ → Reverse.Row A (S s)} {a : ℕ → ℝ}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Update.Dual (Priced reading)
open Update.Ring (input input_two input_le span)
open Update (Layers posterior)
open Integrability (Strong tariff tariff_nonneg budget_le rough_le)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Jet (Panel Tame following)

variable {X : Type} [NormedAddCommGroup X] {κ η : ℝ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hν : IsFreeBoundaryState betaChi ν} {U : Panel A X S}
    {x : ℕ → X} {Z : ℕ → ℕ → Letters A}

open Update.Power (Pair extract)
open Actual.Polynomial (nonlinear leading curve_eq pieces part tail)
open Jet (curve)
variable [Nonempty A] {t : ℕ → ℝ}


omit [Nonempty A] in
theorem Stable.contract (h : Stable b l L R q c V)
    (ht : ∀ᶠ s in l, |t s| ≤ 1) (k : ℕ) :
    Stable b l L R q c (fun s i => t s^k • V s i) := by
  suffices e : Stable b l L R q (c+0) (fun s i => t s^k • V s i) by simpa using e
  refine h.mul ?_
  filter_upwards [ht] with s hs
  simpa only [abs_pow,gain,neg_zero,zero_mul,Real.exp_zero] using
    (pow_le_one₀ (abs_nonneg _) hs (n := k))

omit [Nonempty A] in
theorem Stable.power (h : Stable b l L R q c V)
    (ht : ∀ᶠ s in l, |t s| ≤ gain (-1) (L s)) (k : ℕ) :
    Stable b l L R q (c+k) (fun s i => t s^k • V s i) := by
  refine h.mul ?_
  filter_upwards [ht] with s hs
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) hs k).trans_eq ?_
  rw [gain_pow,mul_neg_one]

variable {U₀ : ℕ → Panel A X S}

set_option maxHeartbeats 1600000 in
theorem high (hw : Frame l L R S q hκ hc hν η)
    (h : ∀ i < N, Tame l R q (following q) (U₀ i))
    (hs : ∀ i < N, Strong l R (fun s => 2*R s) (following q)
      (fun s x j => (U₀ i s x j).2))
    (hf : ∀ i < N, Family l L R (following q) (fun s x j => (U₀ i s x j).2))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (ht : ∀ᶠ s in l, |t s| ≤ 1) :
    Stable 1 l L R q 0 (fun s i => (tail (fun j => U₀ j s (x s) i)
      (nonlinear hc (positive (hw.lower s i) hκ) (positive (hw.lower s (i+1)) hκ) (S s))
      N N (t s)).2) := by
  let M := (N+1)*N
  let T (s i : ℕ) := nonlinear hc (positive (hw.lower s i) hκ)
    (positive (hw.lower s (i+1)) hκ) (S s)
  let P (t : ℝ) : Panel A X S := fun s x i => curve (fun n => U₀ n s x i) N t
  let G (d : ℕ) (t : ℝ) : Panel A X S := fun s x i => T s i d (P t s x i)
  let H (k : ℕ) : Panel A X S := fun s x i =>
    part (fun n => U₀ n s x i) (T s i) (D := N) N M k
  have h₀ (d : ℕ) (t : ℝ) : Family l L R q (fun s x i => (G d t s x i).2) :=
    Family.update hw (Tame.curve h t) (Family.curve (T := U₀) hw.top hf t)
      (Strong.curve (T := U₀) hs t) (d+1)
  have h₁ (k : ℕ) : Family l L R q (fun s x i => (H k s x i).2) := by
    simp only [H,part,Prod.snd_sum]
    exact Family.sum (J := range N)
      (U := fun d s x i => (extract M k (fun t => G d t s x i)).2) hw.top
      (fun d _ => Family.coefficient (T := G d) hw.top (h₀ d) _ _)
  simp only [tail,Prod.snd_sum,Prod.smul_snd]
  exact Stable.sum (J := range (M+1) \ range (N+1))
    (U := fun k s i => t s^(k-(N+1)) • (H k s (x s) i).2) hw.top
    (fun k _ => (baseline hw.top (h₁ k) hx).contract ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
