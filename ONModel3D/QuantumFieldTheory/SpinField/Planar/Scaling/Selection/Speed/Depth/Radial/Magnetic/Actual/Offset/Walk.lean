module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Domain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Repeatedly recenter a test at its parent. The radius grows
additively and the error is charged once per step. -/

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

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Row A N} {C : ℝ} {i : ℕ}

def Start (q : ℕ → Letters A) (Y : ℕ → Row A N) (k t u B L R : ℕ) (C : ℝ) : Prop :=
  ∀ i, Near (2*B) L R i →
    ∀ n ≤ room (wider B) L, ∀ v ∈ box 1, ∀ (h : τ v (box n) ⊆ box N)
      (f : Test A n) {z T : ℝ}, gain (-(B:ℝ)) L ≤ z → Input (q i) k t u z T f →
        |Y i (place h f)| ≤ C*(z^t*T)

def Hop (q : ℕ → Letters A) (Y : ℕ → Row A N) (m k t u B L R : ℕ) (C : ℝ) : Prop :=
  ∀ i, Near (2*B) L R i →
    ∀ n, n+depth m L ≤ room (wider B) L →
    ∀ a ≤ B*L, ∀ v ∈ box (2^(a+1)), ∀ (h : τ v (box n) ⊆ box N)
      (f : Test A n) {z T : ℝ}, gain (-(B:ℝ)) L ≤ z → Input (q i) k t u z T f →
    ∃ p ∈ box (2^a), ∃ (h' : τ p (box (n+depth m L)) ⊆ box N)
      (g : Test A (n+depth m L)), Input (q (i+1)) k t u z T g ∧
      |Y i (place h f)| ≤ C*(z^t*T) + |Y (i+1) (place h' g)|

omit [Nonempty A] in
theorem walk (h₀ : Start q₀ Y k t u B o r C) (h₁ : Hop q₀ Y m k t u B o r C)
    (hm : m+34 ≤ o) (hb : B ≤ o) (hi : Near B o r i) :
    Local (q₀ i) k t u B o ((((B*o:ℕ):ℝ)+1)*C) (Y i) := by
  have h (a j n : ℕ) (hj : i ≤ j) (ht : j+a = i+B*o)
      (hn : n+a*depth m o ≤ room (wider B) o) :
      ∀ v ∈ box (2^a), ∀ (h : τ v (box n) ⊆ box N)
      (f : Test A n) {z T : ℝ}, gain (-(B:ℝ)) o ≤ z → Input (q₀ j) k t u z T f →
        |Y j (place h f)| ≤ ((a:ℝ)+1)*C*(z^t*T) := by
    induction a generalizing j n with
    | zero =>
      have hnear : Near (2*B) o r j := by
        unfold Near at *
        rw [mul_assoc]
        omega
      simpa only [pow_zero,Nat.cast_zero,zero_add,one_mul] using
        h₀ j hnear n (by omega)
    | succ a ih =>
      intro v hv h f z T he hf
      have hnear : Near (2*B) o r j := by
        unfold Near at *
        rw [mul_assoc]
        omega
      rw [Nat.succ_mul] at hn
      obtain ⟨p,hp,h',g,hg,hu⟩ := h₁ j hnear n (by omega) a (by omega) v hv h f he hf
      have hw := ih (j+1) (n+depth m o) (by omega) (by omega) (by omega) p hp h' g he hg
      exact hu.trans ((add_le_add le_rfl hw).trans_eq (by push_cast; ring))
  intro n hn
  exact h (B*o) i n le_rfl rfl (travel hm hb hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
