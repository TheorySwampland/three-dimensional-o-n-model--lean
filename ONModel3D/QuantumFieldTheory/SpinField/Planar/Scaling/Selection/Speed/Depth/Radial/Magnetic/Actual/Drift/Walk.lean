module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Walk
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Accumulate the translation error along a finite chain of
parents, preserving the norm of the test at each step. -/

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

variable {z : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {i : ℕ}

def Hop (z : ℕ → Letters A) (Y : ℕ → Reverse.Row A N) (m k B L R : ℕ) (C : ℝ) : Prop :=
  ∀ i, Near (2*B) L R i → ∀ n, n+depth m L ≤ room (wider B) L →
    ∀ a ≤ B*L, ∀ v ∈ box (2^(a+1)), ∀ (h : τ v (box n) ⊆ box N)
      (h₀ : τ 0 (box n) ⊆ box N) (f : Test A n) {T : ℝ}, normAt (z i) k f ≤ T →
    ∃ p ∈ box (2^a), ∃ (h' : τ p (box (n+depth m L)) ⊆ box N)
      (h₀' : τ 0 (box (n+depth m L)) ⊆ box N) (g : Test A (n+depth m L)),
      normAt (z (i+1)) k g ≤ T ∧
      |Y i (place h f) - Y i (place h₀ f)| ≤
        C*T + |Y (i+1) (place h' g) - Y (i+1) (place h₀' g)|

theorem walk (h₀ : ∀ i, Near (2*B) o r i → Change (z i) 1 k (room (wider B) o) 1 C (Y i))
    (h₁ : Hop z Y m k B o r C)
    (hm : m+34 ≤ o) (hb : B ≤ o) (hi : Near B o r i) :
    Change (z i) 1 k (room B o) (spread B o) ((((B*o:ℕ):ℝ)+1)*C) (Y i) := by
  have h (a j n : ℕ) (hj : i ≤ j) (ht : j+a = i+B*o)
      (hn : n+a*depth m o ≤ room (wider B) o) :
      ∀ v ∈ box (2^a), ∀ (h : τ v (box n) ⊆ box N) (h₀ : τ 0 (box n) ⊆ box N)
      (f : Test A n) {T : ℝ}, normAt (z j) k f ≤ T →
        |Y j (place h f) - Y j (place h₀ f)| ≤ ((a:ℝ)+1)*C*T := by
    induction a generalizing j n with
    | zero =>
      intro v hv h h' f T hf
      have hnear : Near (2*B) o r j := by
        unfold Near at *
        rw [mul_assoc]
        omega
      simpa only [Nat.cast_zero,zero_add,one_mul] using
        (h₀ j hnear).one (by omega : n ≤ _) (show v ∈ box 1 by simpa using hv) h h' hf
    | succ a ih =>
      intro v hv h h' f T hf
      have hnear : Near (2*B) o r j := by
        unfold Near at *
        rw [mul_assoc]
        omega
      rw [Nat.succ_mul] at hn
      obtain ⟨p,hp,hp',hz,g,hg,hu⟩ := h₁ j hnear n (by omega) a (by omega) v hv h h' f hf
      have hw := ih (j+1) (n+depth m o) (by omega) (by omega) (by omega) p hp hp' hz g hg
      exact hu.trans ((add_le_add le_rfl hw).trans_eq (by push_cast; ring))
  intro n hn v hv
  rw [one_smul]
  exact h (B*o) i n le_rfl rfl (travel hm hb hn) v hv

def Small (m : ℕ) (l : Filter ℕ) (L R : ℕ → ℕ) (q : ℕ → ℕ → Letters A) (c : ℝ)
    (V : ∀ s, ℕ → Reverse.Row A (S s)) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ δ > -c, ∀ᶠ s in l, ∀ i, Near B (L s) (R s) i →
    Change (q s i) 1 k (room B (L s)) m (gain δ (L s)) (V s i)

theorem Small.lower (h : Small m l L R q c V) (he : ε ≤ c) : Small m l L R q ε V := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,fun B δ hδ => h B δ ((neg_le_neg he).trans_lt hδ)⟩

theorem price (B : ℕ) (hε : ε < δ) :
    ∀ᶠ s : ℕ in atTop, ((((B*s:ℕ):ℝ)+1)*(4*gain ε s)) ≤ gain δ s := by
  filter_upwards [Offset.charge 1 1 (4*((B:ℝ)+1)) (by positivity) hε] with s h
  refine le_trans ?_ (h s (room_base le_rfl le_rfl))
  rw [pow_one,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Offset.gain_pos ..).le
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
