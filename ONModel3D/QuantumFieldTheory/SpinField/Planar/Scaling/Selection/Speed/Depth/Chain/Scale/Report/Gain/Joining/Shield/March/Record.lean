module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.List

/-! The records used by both the original band and each nested
renewal follow from the same local history. The choice of the
outer or inner stopping rule changes only the valid lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Finset Function
open Shield.Tree (Balls Reach Through shrink)
open Sweep (State Status exposed start)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {s : State T} {i j : T}

open MeasureTheory
open Frontier (Layout Batch Children)
open Sweep (Runs Covered)
open Shield.Tree (Grid Density roots)
open Ledger (Stamp Register Interior)

variable {Ω A U : Type} [MeasurableSpace Ω] [DecidableEq U] {μ ν : Measure Ω}
    {J : T → Ω → ℝ} {a : Ω → A} {θ R r l M D : ℝ} {Z : Zone B} {L : Layout T}
    {h m n b : ℕ} {H : ℕ → Stamp E U} {G : Grid E}

structure Band (Z : Zone B) (L : Layout T) (m n h : ℕ) (R r l : ℝ) : Prop where
  corridor : Corridor Z m R r l h
  radius : 0 < r
  depth : 0 < m
  bottom : ∀ i, shrink r (n+1) < B.radius i
  spacing : Spacing Z L

structure Middle (Z : Zone B) (L : Layout T) (H : ℕ → Stamp E U)
    (i : T) (r R : ℝ) (h : ℕ) : Prop where
  positive : 0 < h
  upper : 3*r ≤ 2*B.radius i
  lower : ∀ b, B.radius i ≤ (H b).ratio*r
  close : ∀ j, Z.use j → dist Z.z (B.center j) ≤ R →
    dist (B.center i) (B.center j) ≤ 10*B.radius i
  inside : (H (L.level i)).horizon ≤ (H (L.level i)).ratio*r
  finer : ∀ j, Z.use j → L.level i < L.level j
  outer : ∀ j, Z.use j → dist Z.z (B.center j) ≤ R →
    ∀ k, L.apart i k → L.apart j k

theorem Middle.interior (hm : Middle Z L H i r R h) (hl : Legal Z R s) :
    Interior H B L s i r where
  upper := hm.upper
  lower := hm.lower
  inside := hm.inside
  close j hj := hm.close j (hl.used j (mark.done hj)) (hl.confined j hj)
  finer j hj := hm.finer j (hl.used j (by simp [hj]))
  outer j hj := hm.outer j (hl.used j (by simp [hj])) (hl.confined j (.inr (.inr hj)))

variable [Fintype T]

theorem History.outer (X : History Z L R l J a θ μ ν)
    (hf : Band Z L m n h R r l) (hg : Register H B L m D) (hd : Density B m M D)
    (hb : b ≤ L.pivot) (hl : ∀ i, Z.use i → b ≤ L.level i)
    (hx : (H b).horizon ≤ (H b).ratio * (((h+1:ℕ):ℝ)*r)) (G : Grid E) :
    Runs (Covered (roots G B m (n+1) Z.z R r h) (2^m) (Batch L b)) J a θ μ ν := by
  refine X.runs hf.corridor hf.radius hf.spacing ?_
  intro s hs he ht
  exact hg.outer hd hf.radius hf.depth hf.bottom ht he.scattered hb
    (fun j hj => hl j (hs.used j (by simp [hj]))) hx G

theorem History.inner (X : History Z L R l J a θ μ ν)
    (hf : Band Z L m n h R r l) (hg : Register H B L m D) (hd : Density B m M D)
    (hm : Middle Z L H i r R h) (G : Grid E) :
    Runs (Covered (roots G B m (n+1) Z.z R r h) (2^m) (Children L i)) J a θ μ ν := by
  refine X.runs hf.corridor hf.radius hf.spacing ?_
  intro s hs he ht
  exact hg.inner hd hf.radius hf.depth hf.bottom ht he.scattered hm.positive (hm.interior hs) G

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
