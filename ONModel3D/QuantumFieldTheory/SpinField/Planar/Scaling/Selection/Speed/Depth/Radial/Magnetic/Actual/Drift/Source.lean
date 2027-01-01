module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Last
import Mathlib.Tactic.Linarith

/-! Each nonlinear contribution has a factor from the field
and hence gains an order in the displacement estimate. -/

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


theorem contribution (hw : Frame l L R S q hκ hc hν η)
    (g : Tame l R q (following q) U) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (hr : Rough l L R (following q) V)
    (h : Stable 1 l L R (following q) c V)
    (ht : ∀ᶠ s in l, |t s| ≤ gain (-1) (L s)) (hd : 1 ≤ d) :
    Stable (width m) l L R q (c+1)
      (fun s i => reading hc (positive (hw.lower s i) hκ) d
        (t s • (U s (x s) i).1) (V s i)) := by
  simp only [Update.Clip.reading_scale]
  exact ((Stable.read hw g hx hr h d).power ht d).lower
    (add_le_add le_rfl (Nat.one_le_cast.mpr hd))

theorem average_term (hw : Frame l L R S q hκ hc hν η)
    (g : Tame l R q (following q) U) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (ht : ∀ᶠ s in l, |t s| ≤ gain (-1) (L s)) (hd : 1 ≤ d) (c : ℝ) :
    Stable (width m) l L R q (c+1)
      (fun s i => reading hc (positive (hw.lower s i) hκ) d
        (t s • (U s (x s) i).1)
        (Update.average (positive (hw.lower s (i+1)) hκ) (S s))) := by
  let hp (s i : ℕ) := positive (hw.lower s (i+1)) hκ
  exact contribution hw g hx (Rough.average (q := following q) hp)
    (Stable.average hp (fun s i => hw.homogeneous s (i+1))) ht hd

theorem pieces_term (hw : Frame l L R S q hκ hc hν η)
    (g : Tame l R q (following q) U) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (hr : Rough l L R (following q) V)
    (h : Stable 1 l L R (following q) c V)
    (ht : ∀ᶠ s in l, |t s| ≤ gain (-1) (L s)) (N : ℕ) :
    Stable (width m) l L R q (c+1)
      (fun s i => (pieces (nonlinear hc (positive (hw.lower s i) hκ)
        (positive (hw.lower s (i+1)) hκ) (S s)) N (t s • (U s (x s) i).1,V s i)).2) := by
  let T (s i : ℕ) := nonlinear hc (positive (hw.lower s i) hκ)
    (positive (hw.lower s (i+1)) hκ) (S s)
  simp only [pieces,Prod.snd_sum]
  exact Stable.sum (J := range N)
    (U := fun d s i => (T s i d (t s • (U s (x s) i).1,V s i)).2) hw.top
    (fun d _ => (contribution hw g hx hr h ht (Nat.succ_pos d)).add
      (average_term hw g hx ht (Nat.succ_pos (d+1)) c) hw.top)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
