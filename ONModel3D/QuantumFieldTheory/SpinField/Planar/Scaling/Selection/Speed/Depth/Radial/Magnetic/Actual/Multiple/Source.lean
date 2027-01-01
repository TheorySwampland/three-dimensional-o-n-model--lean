module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Recurrence

/-! Finite interpolation preserves the estimates at every
sufficiently large lattice multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Offset (Frame Near gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant)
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
    {u J D b h : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono Cost)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {C : ℝ} {i : ℕ}

open Finset
open Jet (Panel Tame following Fields Laws forcing)
open Integrability (cause)

variable [Nonempty A]

omit [Nonempty A] in
theorem Reach.average (hq : ∀ s i T x, 0 < entries (q s i) T x)
    (hh : ∀ s i, Homogeneous (q s i)) :
    Reach b (X := X) l L R q (fun s _ i => Update.average (hq s i) (S s)) := by
  intro B ε
  refine ⟨2,0,le_rfl,fun D => .of_forall fun s _ _ i _ t _ => ?_⟩
  intro n _ v _ h h₀ f T hf
  rw [Drift.mean_place _ (hh s i),Drift.mean_place _ (hh s i),sub_self,abs_zero]
  exact mul_nonneg (Offset.gain_pos ..).le ((normAt_nonneg ..).trans hf)

theorem Reach.update (hw : Frame l L R S q hκ hc hν η) {U : Panel A X S}
    (g : Tame l R q (following q) U)
    (h : Reach (width m) l L R (following q) (fun s x i => (U s x i).2))
    (hr : Strong l R (fun s => 2*R s) (following q) (fun s x i => (U s x i).2))
    (d : ℕ) :
    Reach (width m) l L R q (fun s x i =>
      (Update.Power.update hc (positive (hw.lower s i) hκ) (positive (hw.lower s (i+1)) hκ)
        (S s) d (U s x i)).2) := by
  let hp (s i) := positive (hw.lower s (i+1)) hκ
  exact (h.read hw g hr d).add
    (Reach.read hw g (Reach.average (q := following q) hp
      (fun s i => hw.homogeneous s (i+1))) (Strong.average hp) (d+1)) hw.top

omit [Nonempty A] in
theorem Reach.curve {T : ℕ → Panel A X S}
    (hl : Tendsto L l atTop) (h : ∀ d < n, Reach (width m) l L R q (fun s x i => (T d s x i).2)) (t : ℝ) :
    Reach (width m) l L R q (fun s x i => (Jet.curve (fun j => T j s x i) n t).2) := by
  simp only [Jet.curve,Prod.snd_sum,Prod.smul_snd]
  exact Reach.sum (J := univ) (U := fun (j : Fin n) s x i => t^(j.val+1) • (T j.val s x i).2)
    hl (fun j _ => (h _ j.isLt).scale hl _)

omit [Nonempty A] in
theorem Reach.coefficient {T : ℝ → Panel A X S} (hl : Tendsto L l atTop)
    (h : ∀ t : ℝ, Reach (width m) l L R q (fun s x i => (T t s x i).2)) (n k : ℕ) :
    Reach (width m) l L R q (fun s x i => (Update.Power.extract n k (fun t => T t s x i)).2) := by
  simp only [Update.Power.extract,Prod.snd_sum,Prod.smul_snd]
  exact Reach.sum (J := range (n+1))
    (U := fun j s x i => Update.Power.weight n k j • (T j s x i).2) hl
    (fun j _ => (h j).scale hl _)

theorem forcing_local (hw : Frame l L R S q hκ hc hν η)
    {Y : Fields X q} {F : Laws A X S}
    (h : ∀ d ≤ n, Tame l R q (following q) (Jet.input hκ hw.lower Y F d))
    (g : ∀ d < n, Strong l R (fun s => 2*R s+1) q (fun s x i => F s x d i))
    (e : ∀ d < n, Reach (width m) l L R q (fun s x i => F s x d i)) :
    Reach (width m) l L R q (cause hc hκ hw.lower Y F n) := by
  let U := Jet.input hκ hw.lower Y F
  let P (t : ℝ) : Panel A X S := fun s x i =>
    Jet.curve (fun d => U d s x i) n t
  have hp (t : ℝ) : Tame l R q (following q) (P t) :=
    Tame.curve (U := U) (fun d hd => h d hd.le) t
  have hs (t : ℝ) : Strong l R (fun s => 2*R s) (following q) (fun s x i => (P t s x i).2) :=
    Strong.curve (T := U) (n := n) (fun d hd => (g d hd).shift) t
  have hf (t : ℝ) : Reach (width m) l L R (following q) (fun s x i => (P t s x i).2) :=
    Reach.curve (T := U) (n := n) hw.top (fun d hd => (e d hd).shift hw.top) t
  let T (d : ℕ) (t : ℝ) : Panel A X S := fun s x i =>
    Update.Power.update hc (positive (hw.lower s i) hκ) (positive (hw.lower s (i+1)) hκ)
      (S s) (d+1) (P t s x i)
  have hu (d : ℕ) (t : ℝ) : Reach (width m) l L R q (fun s x i => (T d t s x i).2) :=
    Reach.update hw (hp t) (hf t) (hs t) (d+1)
  have ht : Reach (width m) l L R q (fun s x i => (forcing hκ hw.lower hc Y F n s x i).2) := by
    simp only [forcing,Jet.source,Prod.snd_sum]
    exact Reach.sum (J := range n)
      (U := fun d s x i => (Update.Power.extract ((n+1)^2) (n+1) (fun t => T d t s x i)).2)
      hw.top (fun d _ => Reach.coefficient (T := T d) hw.top (hu d) _ _)
  let hp (s i) := positive (hw.lower s (i+1)) hκ
  exact ht.add (Reach.read hw (h n le_rfl)
    (Reach.average (q := following q) hp (fun s i => hw.homogeneous s (i+1)))
    (Strong.average hp) 1) hw.top


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
