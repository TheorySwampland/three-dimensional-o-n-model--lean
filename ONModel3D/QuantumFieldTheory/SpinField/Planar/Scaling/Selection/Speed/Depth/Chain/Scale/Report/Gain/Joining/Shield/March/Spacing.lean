module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Register
import Mathlib.Tactic.Linarith

/-! The predecessor cone covers every pair of intersecting local tests.
A candidate thus sees the prescribed prefix and no old mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Finset Function
open Shield.Tree (Balls Reach Through shrink)
open Sweep (State Status exposed start)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {s : State T} {i j : T}

open Frontier (Layout)

variable {Z : Zone B} {L : Layout T} {R : ℝ}

def Spacing (Z : Zone B) (L : Layout T) : Prop :=
  ∀ i j, Z.use i → Z.use j → i ≠ j → ¬ L.apart i j → Prior B i j ∨ Prior B j i

theorem Next.earlier (ha : Next Z s i) (hs : Spacing Z L)
    (hu : Z.use j) (hne : i ≠ j) (hn : ¬ L.apart i j)
    (hj : B.radius i ≤ B.radius j) : s j = .agree := by
  have hp := (hs i j ha.use hu hne hn).resolve_left (fun h => h.1.not_ge hj)
  have hm : ¬ mark s j := by
    intro hm
    linarith only [ha.avoids j hm,hp.2,hp.1,B.positive j]
  have hf := ha.before j hu hp
  unfold mark exposed at hm
  cases he : s j <;> simp [he] at hm hf ⊢

theorem Next.later (ha : Next Z s i) (ho : Ordered Z s) (hs : Spacing Z L)
    (hu : Z.use j) (hne : i ≠ j) (hn : ¬ L.apart i j)
    (hj : B.radius j ≤ B.radius i) : s j = .fresh := by
  have hp := (hs i j ha.use hu hne hn).resolve_right (fun h => h.1.not_ge hj)
  by_contra hf
  exact ho.lower _ hf i ha.use hp ha.fresh

theorem Next.clear (ha : Next Z s i) (ho : Ordered Z s) (hs : Spacing Z L)
    (hj : mark s j) : L.apart i j := by
  have hu := ho.used j hj.done
  have hn : i ≠ j := fun e => hj.done (e ▸ ha.fresh)
  by_contra he
  rcases le_total (B.radius i) (B.radius j) with h|h
  · have heq := ha.earlier hs hu hn he h
    simp [mark,exposed,heq] at hj
  exact hj.done (ha.later ho hs hu hn he h)

def Separate (L : Layout T) (s : State T) : Prop :=
  ∀ i j, mark s i → mark s j → i ≠ j → L.apart i j

theorem Separate.start (L : Layout T) : Separate L (Sweep.start T) :=
  fun _ _ h => (h.done rfl).elim

theorem Separate.step (h : Separate L s) (ha : Next Z s i) (ho : Ordered Z s)
    (hs : Spacing Z L) (v : Status) : Separate L (update s i v) := by
  intro j k hj hk hne
  by_cases he : j = i
  · subst j
    exact ha.clear ho hs (previous hk hne.symm)
  by_cases hf : k = i
  · subst k
    exact L.symmetric (ha.clear ho hs (previous hj he))
  exact h _ _ (previous hj he) (previous hk hf) hne

theorem Separate.scattered (h : Separate L s) : Ledger.Scattered L s :=
  fun _ _ hi hj => h _ _ (.inr (.inr hi)) (.inr (.inr hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
