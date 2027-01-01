module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Operation

/-! Lower degree bounds suffice for every coefficient in the
nonlinear source of the reverse equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Finset Reference
open Meet.Green (discount discount_pos)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {N R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {V W : Rows A X S}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update.Ring (Physical Step)
open Jet (Panel Tame following)

local notation "Ω" => SpinConfiguration 2

variable [Nonempty A] {m : ℕ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η κ : ℝ} {hc : Meet.Mixing.Interior K} {n : ℕ}
    {U : Panel A X S}
open Jet (input forcing Fields Laws)

omit [Nonempty A] in
theorem Strong.curve {T : ℕ → Panel A X S}
    (h : ∀ d < n, Strong l R N q (fun s x i => (T d s x i).2)) (t : ℝ) :
    Strong l R N q (fun s x i => (Jet.curve (fun j => T j s x i) n t).2) := by
  simp only [Jet.curve,Prod.snd_sum,Prod.smul_snd]
  exact Strong.sum (J := univ) (U := fun (j : Fin n) s x i => t^(j.val+1) • (T j.val s x i).2)
    (fun j _ => (h _ j.isLt).scale _)

omit [Nonempty A] in
theorem Strong.coefficient {T : ℝ → Panel A X S}
    (h : ∀ t : ℝ, Strong l R N q (fun s x i => (T t s x i).2)) (n k : ℕ) :
    Strong l R N q (fun s x i => (Update.Power.extract n k (fun t => T t s x i)).2) := by
  simp only [Update.Power.extract,Prod.snd_sum,Prod.smul_snd]
  exact Strong.sum (J := range (n+1))
    (U := fun j s x i => Update.Power.weight n k j • (T j s x i).2) (fun j _ => (h j).scale _)

theorem forcing_strong (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    {Y : Fields X q} {F : Laws A X S}
    (hr : Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (h : ∀ d < n, Tame l R q (following q) (input hκ hq Y F d))
    (g : ∀ d < n, Strong l R (fun s => 2*R s+1) q (fun s x i => F s x d i)) :
    Strong l R (fun s => 2*R s) q (fun s x i => (forcing hκ hq hc Y F n s x i).2) := by
  let P (t : ℝ) : Panel A X S := fun s x i =>
    Jet.curve (fun d => input hκ hq Y F d s x i) n t
  have hp (t : ℝ) : Tame l R q (following q) (P t) := Tame.curve h t
  have hw (t : ℝ) : Strong l R (fun s => 2*R s) (following q) (fun s x i => (P t s x i).2) :=
    Strong.curve (T := input hκ hq Y F) (n := n) (fun d hd => (g d hd).shift) t
  let T (d : ℕ) (t : ℝ) : Panel A X S := fun s x i =>
    Update.Power.update hc (positive (hq s i) hκ) (positive (hq s (i+1)) hκ)
      (S s) (d+1) (P t s x i)
  have hu (d : ℕ) (t : ℝ) : Strong l R (fun s => 2*R s) q (fun s x i => (T d t s x i).2) :=
    (hw t).update (hp t) hr ht (fun s i => positive (hq s i) hκ)
      (fun s i => positive (hq s (i+1)) hκ) (d+1)
  simp only [forcing,Jet.source,Prod.snd_sum]
  exact Strong.sum (J := range n)
    (U := fun d s x i => (Update.Power.extract ((n+1)^2) (n+1) (fun t => T d t s x i)).2)
    (fun d _ => Strong.coefficient (T := T d) (hu d) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
