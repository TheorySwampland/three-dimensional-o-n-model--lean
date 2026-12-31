module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A marked pair of crossings for a cut through either a shallow
graph or the corner at the end of the pivot sweep. The two shoulders
can use independent axes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar

open Metric Set
open Strong.Edge (Inner Shoulder Sides two_points)

variable {N : Set ℂ} {c : ℂ} {s e f : ℝ} {u v : Circle}

theorem marked_pair (a : Shoulder N c u s e) (b : Shoulder N c v s f)
    (ho : IsOpen N) (hs : 0 < s) (he : |e| = 1) (hf : |f| = 1)
    (h : ∀ z ∈ frontier N, |dist z c - 15*s| < s →
      Strong.Edge.Collar c u s e z ∨ Strong.Edge.Collar c v s f z)
    (hd : ∀ p q, Inner c u s e p → Inner c v s f q → 100*(1/100000)*(24*s) ≤ dist p q) :
    ∃ g : Pair N c (24*s), g.cross.points.Nonempty := by
  classical
  obtain ⟨p,hi,hp,hr⟩ := a.point_exists hs he
  obtain ⟨q,hj,hq,ht⟩ := b.point_exists hs hf
  let S : Finset ℂ := {p,q}
  have hS {z} : z ∈ S ↔ z = p ∨ z = q := by simp [S]
  have hc (z : ℂ) (hz : z ∈ S) : Read.Cut.RoundAt N z (100*(1/100000)*(24*s)) := by
    rcases hS.mp hz with rfl|rfl
    · exact a.circle he hs hi hr
    exact b.circle hf hs hj ht
  have hs' : 0 < 100*(1/100000)*(24*s) := by positivity
  refine ⟨⟨ho,⟨15*s,?_,s,?_,4,by norm_num,S,?_,?_,
    fun z hz => (hc z hz).patch hs'⟩,by norm_num,?_,?_,?_,?_,hc⟩,p,hS.mpr (.inl rfl)⟩
  · constructor <;> linarith only [hs]
  · constructor <;> linarith only [hs]
  · intro z hz
    exact (hS.mp hz).elim (fun h => h.symm ▸ hp) (fun h => h.symm ▸ hq)
  · intro z hz hu
    rcases h z hz hu with hl|hl
    · exact ⟨p,hS.mpr (.inl rfl),a.near hs he hi hp hr hz hl hu⟩
    exact ⟨q,hS.mpr (.inr rfl),b.near hs hf hj hq ht hz hl hu⟩
  · norm_num
  · linarith only [hs]
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro z hz w hw hn
  rcases hS.mp hz with rfl|rfl <;> rcases hS.mp hw with rfl|rfl
  · exact (hn rfl).elim
  · exact hd _ _ hi hj
  · exact (hd _ _ hi hj).trans_eq (dist_comm _ _)
  exact (hn rfl).elim

theorem sides_pair (h : Sides N c u s) : ∃ g : Pair N c (24*s), g.cross.points.Nonempty := by
  have hm : |(-1:ℝ)| = 1 := by norm_num
  obtain ⟨a⟩ := h.shoulders 1 abs_one
  obtain ⟨b⟩ := h.shoulders _ hm
  refine marked_pair a b h.opened h.pos abs_one hm ?_ fun _ _ => two_points
  intro z hz hu
  obtain ⟨e,he,hl⟩ := h.locate hz hu
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · exact .inl hl
  exact .inr hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar
