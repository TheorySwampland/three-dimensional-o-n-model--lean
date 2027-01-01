module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Family
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential accuracy of a translation estimate on all local
tests of admissible size. -/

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


def Stable (b : ℕ) (l : Filter ℕ) (L R : ℕ → ℕ) (q : ℕ → ℕ → Letters A) (c : ℝ)
    (V : ∀ s, ℕ → Reverse.Row A (S s)) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ δ > -c, ∀ᶠ s in l, ∀ i, Near B (L s) (R s) i →
    Change (q s i) b k (room B (L s)) (spread B (L s)) (gain δ (L s)) (V s i)

namespace Stable

theorem zero : Stable b l L R q c (S := S) (fun _ _ => 0) := by
  refine ⟨2,le_rfl,fun B δ _ => .of_forall fun s i _ => ?_⟩
  intro n _ v _ hi h₀ f T hf
  rw [LinearMap.zero_apply,LinearMap.zero_apply,sub_self,abs_zero]
  exact mul_nonneg (Offset.gain_pos ..).le ((normAt_nonneg ..).trans hf)

theorem lower (h : Stable b l L R q c V) (he : ε ≤ c) : Stable b l L R q ε V := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,fun B δ hδ => h B δ ((neg_le_neg he).trans_lt hδ)⟩

theorem congr (h : Stable b l L R q c V)
    (he : ∀ B : ℕ, ∀ᶠ s in l, ∀ i, Near B (L s) (R s) i → V s i = W s i) :
    Stable b l L R q c W := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  filter_upwards [h B δ hδ,he B] with s hs he i hi
  rw [← he i hi]
  exact hs i hi

theorem add (h : Stable b l L R q c V) (g : Stable b l L R q c W)
    (hl : Tendsto L l atTop) :
    Stable b l L R q c (fun s i => V s i + W s i) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨j,_,g⟩ := g
  refine ⟨max k j,hk.trans (le_max_left ..),fun B δ hδ => ?_⟩
  obtain ⟨ε,hε,hε'⟩ := exists_between hδ
  filter_upwards [h B ε hε,g B ε hε,hl.eventually (gain_later 2 hε')] with s hs gs he i hi
  rw [two_mul] at he
  exact (((hs i hi).mono (le_max_left k j) le_rfl le_rfl le_rfl).add
    ((gs i hi).mono (le_max_right ..) le_rfl le_rfl le_rfl)).mono le_rfl le_rfl le_rfl he

theorem sum {I : Type} {J : Finset I} {U : I → ∀ s, ℕ → Reverse.Row A (S s)}
    (hl : Tendsto L l atTop) (h : ∀ j ∈ J, Stable b l L R q c (U j)) :
    Stable b l L R q c (fun s i => ∑ j ∈ J, U j s i) := by
  induction J using Finset.induction_on with
  | empty => simpa using (zero (b := b) (l := l) (L := L) (R := R) (q := q) (c := c) (S := S))
  | @insert j J hj ih =>
    simp only [sum_insert hj]
    exact (h _ (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi)) hl

theorem mul (h : Stable b l L R q c V) (ha : ∀ᶠ s in l, |a s| ≤ gain (-ε) (L s)) :
    Stable b l L R q (c+ε) (fun s i => a s • V s i) := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  filter_upwards [h B (δ+ε) (by linarith),ha] with s hs ha i hi
  refine ((hs i hi).scale (a s)).mono le_rfl le_rfl le_rfl ?_
  exact (mul_le_mul_of_nonneg_right ha (Offset.gain_pos ..).le).trans_eq
    (by rw [← gain_add,show -ε+(δ+ε) = δ by ring])

theorem sub (h : Stable b l L R q c V) (g : Stable b l L R q c W)
    (hl : Tendsto L l atTop) :
    Stable b l L R q c (fun s i => V s i - W s i) := by
  have he := g.mul (ε := 0) (a := fun _ => -1) (.of_forall fun _ => by simp [gain])
  simp only [add_zero] at he
  simp only [sub_eq_add_neg]
  apply (h.add he hl).congr
  exact fun _ => .of_forall fun s i _ => congrArg (V s i + ·) (neg_one_smul ℝ (W s i))

end Stable

variable {X : Type} [NormedAddCommGroup X] {U : Integrability.Rows A X S} {x : ℕ → X}

theorem baseline (hl : Tendsto L l atTop) (h : Family l L R q U)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) :
    Stable 1 l L R q 0 (fun s => U s (x s)) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨k,hk,h⟩ := h 0
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  rw [neg_zero] at hδ
  filter_upwards [h B _ (half_pos hδ),hl.eventually (gain_later 2 (half_lt_self hδ)),hx]
    with s hs he hx i hi
  exact (local_change (hs _ hx i hi) (by omega)).mono le_rfl le_rfl le_rfl he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
