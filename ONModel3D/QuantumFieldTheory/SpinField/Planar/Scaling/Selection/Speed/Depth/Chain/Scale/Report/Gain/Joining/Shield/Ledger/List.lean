module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Register
import Mathlib.Tactic.Positivity

/-! The lists left by a crossing satisfy the full
geometric conditions of the renewal. The count is on the actual
paths and does not use the ambient empty volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger

open Finset
open Shield.Tree (Balls Grid shrink family forest InBox Child Far Density Short Spaced Along)
open Sweep (Witness State)
open scoped Classical

variable {T E U : Type} [MetricSpace E] [DecidableEq U] {B : Balls T E}
    {G : Grid E} {w : Witness T} {z y : E} {r D M : ℝ} {m n : ℕ}

open Frontier (Layout Batch Children)
open Shield.Tree (Through roots)
open Sweep (Covered exposed)

variable {L : Layout T} {H : ℕ → Stamp E U}
    {s : State T} {i : T} {R : ℝ} {h b : ℕ} {S : Finset T}

variable [Fintype T]

theorem Register.batch (hg : Register H B L m D) (hd : Density B m M D)
    (hr : 0 < r) (hs : Scattered L s) (hb : b ≤ L.pivot)
    (hl : ∀ j, s j = .hit → b ≤ L.level j)
    (hx : (H b).horizon ≤ (H b).ratio * (((h+1:ℕ):ℝ)*r))
    (hw : w ∈ roots G B m n z R r h) (ha : Along G B s m n r w)
    (hu : S ⊆ w.high) (hk : S.card = w.tips) (ht : ∀ i ∈ S, s i = .hit) :
    Batch L b S := by
  refine ⟨hb,fun _ hi => hl _ (ht _ hi),
    fun _ hi _ hj => hs _ _ (ht _ hi) (ht _ hj),?_⟩
  rw [hg.book]
  have hp : 0 ≤ (H b).ratio := le_trans (by norm_num) (H b).large
  have hm : h+1 ≤ S.card := (mass hw hr).trans_eq hk.symm
  have hn := hx.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hr.le) hp)
  refine ((H b).full hd (hg.wide b) hr ha hu hk hn).trans (Nat.mul_le_mul_right _ ?_)
  exact (hg.paid b).trans (by omega)

theorem Register.children (hg : Register H B L m D) (hd : Density B m M D)
    (hr : 0 < r) (hh : 0 < h) (hs : Scattered L s) (hi : Interior H B L s i r)
    (hw : w ∈ roots G B m n z R r h) (ha : Along G B s m n r w)
    (hu : S ⊆ w.high) (hk : S.card = w.tips) (ht : ∀ j ∈ S, s j = .hit) :
    Children L i S := by
  refine ⟨?_,fun _ hj => hi.finer _ (ht _ hj),
    fun _ hj _ hk => hs _ _ (ht _ hj) (ht _ hk),fun _ hj => hi.outer _ (ht _ hj),
    ?_,fun {b I} _ _ => hg.shift hd hr hi ha hu hk b I⟩
  · rw [hk]
    exact le_trans (by omega) (mass hw hr)
  rw [hg.book]
  have hp : 0 < S.card := (Nat.succ_pos h).trans_le ((mass hw hr).trans_eq hk.symm)
  have hR : 0 ≤ (H (L.level i)).ratio := le_trans (by norm_num) (H _).large
  have hn := hi.inside.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hr.le (Nat.one_le_cast.mpr hp)) hR)
  exact ((H _).full hd (hg.wide _) hr ha hu hk hn).trans
    (Nat.mul_le_mul_right _ (hg.paid _))

theorem Register.outer (hg : Register H B L m D) (hd : Density B m M D)
    (hr : 0 < r) (hm : 0 < m) (hf : ∀ i, shrink r (n+1) < B.radius i)
    (ht : Through B s m z R r h) (hs : Scattered L s) (hb : b ≤ L.pivot)
    (hl : ∀ j, s j = .hit → b ≤ L.level j)
    (hx : (H b).horizon ≤ (H b).ratio * (((h+1:ℕ):ℝ)*r)) (G : Grid E) :
    Covered (roots G B m (n+1) z R r h) (2^m) (Batch L b) s := by
  obtain ⟨w,hw,he,ha⟩ := ht.found hr hm hf G
  exact ⟨w,hw,he,fun _ hu hk ho => hg.batch hd hr hs hb hl hx hw ha hu hk ho⟩

theorem Register.inner (hg : Register H B L m D) (hd : Density B m M D)
    (hr : 0 < r) (hm : 0 < m) (hf : ∀ i, shrink r (n+1) < B.radius i)
    (ht : Through B s m z R r h) (hs : Scattered L s) (hh : 0 < h)
    (hi : Interior H B L s i r) (G : Grid E) :
    Covered (roots G B m (n+1) z R r h) (2^m) (Children L i) s := by
  obtain ⟨w,hw,he,ha⟩ := ht.found hr hm hf G
  exact ⟨w,hw,he,fun _ hu hk ho => hg.children hd hr hh hs hi hw ha hu hk ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger
end
