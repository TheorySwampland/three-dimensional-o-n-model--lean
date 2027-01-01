module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Forcing

/-! Interpolation and the simultaneous homogeneous update inherit
the translated prices. -/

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
open Jet (Panel Tame following)

omit [Nonempty A] in
theorem Family.average (hq : ∀ s i T x, 0 < entries (q s i) T x)
    (hh : ∀ s i, Homogeneous (q s i)) :
    Family (X := X) l L R q (fun s _ i => Update.average (hq s i) (S s)) := by
  refine ⟨0,fun t => ⟨2,le_rfl,fun B δ hδ =>
    .of_forall fun s _ _ i _ => ?_⟩⟩
  intro n hn v hv h f z T _ hf
  have hu := hf.placed (hq s i) (hh s i) two_pos h
  have he := Fine.average (hq s i) (S s) t _ le_rfl _
    _ ⟨hu.positive,hu.small⟩ _ hu.amplitude hu.high hu.low
  rw [Reverse.lift_self,pow_zero,mul_one,one_mul] at he
  exact he.trans (le_mul_of_one_le_left hf.scale (gain_one hδ.le _))

theorem Family.update (hw : Frame l L R S q hκ hc hν η) {U : Panel A X S}
    (g : Tame l R q (following q) U)
    (h : Family l L R (following q) (fun s x i => (U s x i).2))
    (hr : Strong l R (fun s => 2*R s) (following q) (fun s x i => (U s x i).2))
    (d : ℕ) :
    Family l L R q (fun s x i =>
      (Update.Power.update hc (positive (hw.lower s i) hκ) (positive (hw.lower s (i+1)) hκ)
        (S s) d (U s x i)).2) := by
  let hp (s i) := positive (hw.lower s (i+1)) hκ
  exact (h.read hw g hr d).add
    (Family.read hw g (Family.average (q := following q) hp
      (fun s i => hw.homogeneous s (i+1))) (Strong.average hp) (d+1)) hw.top

omit [Nonempty A] in
theorem Family.curve {T : ℕ → Panel A X S}
    (hl : Tendsto L l atTop) (h : ∀ d < n, Family l L R q (fun s x i => (T d s x i).2)) (t : ℝ) :
    Family l L R q (fun s x i => (Jet.curve (fun j => T j s x i) n t).2) := by
  simp only [Jet.curve,Prod.snd_sum,Prod.smul_snd]
  exact Family.sum (J := univ) (U := fun (j : Fin n) s x i => t^(j.val+1) • (T j.val s x i).2)
    hl (fun j _ => (h _ j.isLt).scale hl _)

omit [Nonempty A] in
theorem Family.coefficient {T : ℝ → Panel A X S} (hl : Tendsto L l atTop)
    (h : ∀ t : ℝ, Family l L R q (fun s x i => (T t s x i).2)) (n k : ℕ) :
    Family l L R q (fun s x i => (Update.Power.extract n k (fun t => T t s x i)).2) := by
  simp only [Update.Power.extract,Prod.snd_sum,Prod.smul_snd]
  exact Family.sum (J := range (n+1))
    (U := fun j s x i => Update.Power.weight n k j • (T j s x i).2) hl
    (fun j _ => (h j).scale hl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
