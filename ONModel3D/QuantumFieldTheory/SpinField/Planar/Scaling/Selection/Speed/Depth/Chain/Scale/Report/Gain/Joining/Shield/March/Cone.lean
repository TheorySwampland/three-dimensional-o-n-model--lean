module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Through
import Mathlib.Tactic.Linarith

/-! The active strip is the simultaneous upper bound on all source
heights with a lower bound at one source. It is closed under the
cone of local predecessors, including across changes of level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Finset Function
open Shield.Tree (Balls Reach Through shrink)
open Sweep (State Status exposed start)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {s : State T} {i j : T}

structure Zone {T E : Type} [MetricSpace E] (B : Balls T E) where
  use : T → Prop
  z : E
  outer : ℝ

def mark (s : State T) (i : T) := s i = .first ∨ exposed (s i)

theorem mark.done (h : mark s i) : s i ≠ .fresh := by
  rcases h with h | h | h <;> simp [h]

def Prior (B : Balls T E) (i j : T) :=
  B.radius j < B.radius i ∧
  dist (B.center i) (B.center j) ≤ (B.radius i - B.radius j)/30

variable {Z : Zone B}

structure Active (Z : Zone B) (s : State T) (i : T) : Prop where
  use : Z.use i
  rim : dist Z.z (B.center i) ≤ Z.outer + B.radius i/30
  avoids : ∀ j, mark s j →
    B.radius j/2 ≤ dist (B.center j) (B.center i) + B.radius i/30
  touches : Z.outer ≤ dist Z.z (B.center i) + B.radius i/30 ∨
    ∃ j, mark s j ∧ dist (B.center j) (B.center i) ≤ B.radius j/2 + B.radius i/30

theorem Active.prior (h : Active Z s i) (hu : Z.use j) (hp : Prior B j i) :
    Active Z s j := by
  have hd := hp.2
  have he := dist_comm (B.center i) (B.center j)
  refine ⟨hu,?_,?_,?_⟩
  · linarith only [h.rim,hd,he,dist_triangle Z.z (B.center i) (B.center j)]
  · intro k hk
    linarith only [h.avoids k hk,hd,dist_triangle (B.center k) (B.center j) (B.center i)]
  rcases h.touches with h | ⟨k,hk,h⟩
  · left
    linarith only [h,hd,dist_triangle Z.z (B.center j) (B.center i)]
  right
  exact ⟨k,hk,by
    linarith only [h,hd,he,dist_triangle (B.center k) (B.center i) (B.center j)]⟩

structure Next (Z : Zone B) (s : State T) (i : T) : Prop extends Active Z s i where
  fresh : s i = .fresh
  before : ∀ j, Z.use j → Prior B j i → s j ≠ .fresh

def Closed (Z : Zone B) (s : State T) := ∀ i, Active Z s i → s i ≠ .fresh

theorem next_or_closed [Fintype T] (Z : Zone B) (s : State T) :
    (∃ i, Next Z s i) ∨ Closed Z s := by
  by_cases h : Closed Z s
  · exact .inr h
  left
  unfold Closed at h
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  let S := univ.filter fun i => Active Z s i ∧ s i = .fresh
  obtain ⟨i,hi,hm⟩ := exists_max_image S B.radius
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj,he⟩⟩
  obtain ⟨ha,hf⟩ := (mem_filter.mp hi).2
  exact ⟨i,ha,hf,fun k hu hp hk => hp.1.not_ge
    (hm k (mem_filter.mpr ⟨mem_univ _,ha.prior hu hp,hk⟩))⟩

structure Ordered (Z : Zone B) (s : State T) : Prop where
  used : ∀ i, s i ≠ .fresh → Z.use i
  lower : ∀ i, s i ≠ .fresh → ∀ j, Z.use j → Prior B j i → s j ≠ .fresh

theorem Ordered.start (Z : Zone B) : Ordered Z (Sweep.start T) :=
  ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim⟩

theorem keep {v : Status} (hv : v ≠ .fresh) (h : s j ≠ .fresh) :
    update s i v j ≠ .fresh := by
  by_cases he : j = i
  · simpa [he] using hv
  simpa [he] using h

theorem Ordered.step (h : Ordered Z s) (ha : Next Z s i) {v : Status} (hv : v ≠ .fresh) :
    Ordered Z (update s i v) := by
  constructor
  · intro j hj
    by_cases he : j = i
    · exact he.symm ▸ ha.use
    exact h.used _ (by simpa [he] using hj)
  intro j hj k hu hp
  apply keep hv
  by_cases he : j = i
  · subst j
    exact ha.before _ hu hp
  exact h.lower j (by simpa [he] using hj) k hu hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
