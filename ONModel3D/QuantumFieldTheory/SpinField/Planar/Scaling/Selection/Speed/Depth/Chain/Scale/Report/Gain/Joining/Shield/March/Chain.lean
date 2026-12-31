module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Cone
import Mathlib.Tactic.Linarith

/-! Every mark is connected to a mark on the outer rim. Reaching
the inner cutoff therefore forces a long chain of marked balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Finset Function
open Shield.Tree (Balls Reach Through shrink)
open Sweep (State Status exposed start)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {s : State T} {i j : T}

variable {Z : Zone B} {v : Status} {R r l : ℝ} {h m : ℕ}

def Linked (Z : Zone B) (s : State T) : Prop :=
  ∀ i, mark s i → ∃ j, Reach B (mark s) j i ∧ Z.outer ≤ dist Z.z (B.center j) + B.radius j/30

theorem Linked.start (Z : Zone B) : Linked Z (Sweep.start T) :=
  fun _ h => (h.done rfl).elim

theorem old (ha : Next Z s i) (v : Status) (j : T) (hj : mark s j) :
    mark (update s i v) j := by
  have ne : j ≠ i := fun e => hj.done (e.symm ▸ ha.fresh)
  simpa [mark,ne] using hj

theorem previous (h : mark (update s i v) j) (hne : j ≠ i) : mark s j := by
  simpa [mark,hne] using h

theorem Linked.step (h : Linked Z s) (ha : Next Z s i) (v : Status) :
    Linked Z (update s i v) := by
  intro k hk
  by_cases he : k = i
  · subst k
    rcases ha.touches with h₀|⟨j,hj,hd⟩
    · exact ⟨i,.root hk,h₀⟩
    obtain ⟨a,hr,he⟩ := h j hj
    exact ⟨a,.step (hr.mono (old ha v)) hk (by
      unfold Tree.Touch
      linarith only [hd,B.positive i,B.positive j]),he⟩
  obtain ⟨a,hr,he⟩ := h k (previous hk he)
  exact ⟨a,hr.mono (old ha v),he⟩

structure Corridor (Z : Zone B) (m : ℕ) (R r l : ℝ) (h : ℕ) : Prop where
  small : ∀ i, Z.use i → B.radius i ≤ shrink r (m+1)
  rim : Z.outer + shrink r (m+1) ≤ R
  ample : l + 2*shrink r (m+1) + (16*(h:ℝ)+4)*r ≤ Z.outer

structure Legal (Z : Zone B) (R : ℝ) (s : State T) : Prop extends Ordered Z s where
  linked : Linked Z s
  confined : ∀ i, mark s i → dist Z.z (B.center i) ≤ R

theorem Legal.start (Z : Zone B) (R : ℝ) : Legal Z R (Sweep.start T) :=
  ⟨Ordered.start Z,Linked.start Z,fun _ h => (h.done rfl).elim⟩

theorem Legal.step (hc : Corridor Z m R r l h) (hs : Legal Z R s)
    (ha : Next Z s i) (hv : v ≠ .fresh) : Legal Z R (update s i v) := by
  refine ⟨hs.toOrdered.step ha hv,hs.linked.step ha v,?_⟩
  intro j hj
  by_cases he : j = i
  · subst j
    linarith only [ha.rim,hc.small _ ha.use,hc.rim,B.positive i]
  exact hs.confined j (previous hj he)

theorem Legal.through (hc : Corridor Z m R r l h) (hs : Legal Z R s)
    (ha : Active Z s i) (hi : dist Z.z (B.center i) ≤ l) :
    Through B s m Z.z R r h := by
  have hb (j : T) (hj : mark s j) := hc.small j (hs.used j hj.done)
  have hd := hc.small _ ha.use
  have hp : 0 ≤ (16*(h:ℝ)+4)*r := by
    have h₁ := (B.positive i).trans_le hd
    unfold shrink at h₁
    have hr : 0 < r := lt_of_not_ge fun hn => h₁.not_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))
    positivity
  rcases ha.touches with he | ⟨k,hk,he⟩
  · linarith only [he,hi,hc.ample,hd,hp,B.positive i]
  obtain ⟨a,hr,h₀⟩ := hs.linked k hk
  refine ⟨mark s,a,k,fun _ h => h,hr,hb,hs.confined _ hr.initial,?_⟩
  linarith only [h₀,hc.ample,hi,he,hd,hb _ hk,hb _ hr.initial,B.positive i,
    dist_triangle Z.z (B.center i) (B.center k),
    dist_triangle Z.z (B.center k) (B.center a),
    dist_comm (B.center k) (B.center i),dist_comm (B.center k) (B.center a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
