module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Recurrence

/-! Close all the lower terms of the signed source at once,
using the centered and the translated estimates on the same curves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

open Finset
open Jet (Panel Tame following Fields Laws forcing)
open Integrability (cause)

theorem forcing_local (hw : Frame l L R S q hκ hc hν η)
    {Y : Fields X q} {F : Laws A X S}
    (h : ∀ d ≤ n, Tame l R q (following q) (Jet.input hκ hw.lower Y F d))
    (g : ∀ d < n, Strong l R (fun s => 2*R s+1) q (fun s x i => F s x d i))
    (e : ∀ d < n, Family l L R q (fun s x i => F s x d i)) :
    Family l L R q (cause hc hκ hw.lower Y F n) := by
  let U := Jet.input hκ hw.lower Y F
  let P (t : ℝ) : Panel A X S := fun s x i =>
    Jet.curve (fun d => U d s x i) n t
  have hp (t : ℝ) : Tame l R q (following q) (P t) :=
    Tame.curve (U := U) (fun d hd => h d hd.le) t
  have hs (t : ℝ) : Strong l R (fun s => 2*R s) (following q) (fun s x i => (P t s x i).2) :=
    Strong.curve (T := U) (n := n) (fun d hd => (g d hd).shift) t
  have hf (t : ℝ) : Family l L R (following q) (fun s x i => (P t s x i).2) :=
    Family.curve (T := U) (n := n) hw.top (fun d hd => (e d hd).shift hw.top) t
  let T (d : ℕ) (t : ℝ) : Panel A X S := fun s x i =>
    Update.Power.update hc (positive (hw.lower s i) hκ) (positive (hw.lower s (i+1)) hκ)
      (S s) (d+1) (P t s x i)
  have hu (d : ℕ) (t : ℝ) : Family l L R q (fun s x i => (T d t s x i).2) :=
    Family.update hw (hp t) (hf t) (hs t) (d+1)
  have ht : Family l L R q (fun s x i => (forcing hκ hw.lower hc Y F n s x i).2) := by
    simp only [forcing,Jet.source,Prod.snd_sum]
    exact Family.sum (J := range n)
      (U := fun d s x i => (Update.Power.extract ((n+1)^2) (n+1) (fun t => T d t s x i)).2)
      hw.top (fun d _ => Family.coefficient (T := T d) hw.top (hu d) _ _)
  let hp (s i) := positive (hw.lower s (i+1)) hκ
  exact ht.add (Family.read hw (h n le_rfl)
    (Family.average (q := following q) hp (fun s i => hw.homogeneous s (i+1)))
    (Strong.average hp) 1) hw.top

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
