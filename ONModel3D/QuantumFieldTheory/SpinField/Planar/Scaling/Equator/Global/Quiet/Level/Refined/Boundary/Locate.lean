module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Position
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-! Every contributing window supplies a pair of nearby points,
one in the region and the other outside. Hence a net of points
on the frontier also covers the contributing labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Set Metric
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

open Refined.Refinement (lift)
open Refined.Cell (grid strip anchor Fine)

variable {z : ι → ℂ} {s t : ℝ} {u v : ℂ} {D : ι → Set ℂ} {F : Set ℂ}

def Net (F : Set ℂ) (s : ℝ) (K : Finset ℂ) : Prop :=
  ∀ u ∈ F, ∃ v ∈ K, dist u v ≤ s

theorem between (ho : IsOpen F) (hu : u ∈ F) (hv : v ∉ F) :
    ∃ w ∈ frontier F, dist u w ≤ dist u v := by
  by_contra hn
  let A := closedBall u (dist u v)
  have h (w : ℂ) (hw : w ∈ A) (he : w ∉ F) : w ∈ (closure F)ᶜ := by
    intro h
    exact hn ⟨w,⟨h,fun hm => he (interior_subset hm)⟩,(dist_comm ..).trans_le (mem_closedBall.mp hw)⟩
  have hu' : u ∈ A := mem_closedBall_self dist_nonneg
  have hv' : v ∈ A := mem_closedBall.mpr (dist_comm ..).le
  have hs : A ⊆ F ∪ (closure F)ᶜ := by
    intro w hw
    by_cases he : w ∈ F
    · exact .inl he
    exact .inr (h w hw he)
  obtain ⟨w,_,hw,hh⟩ := (convex_closedBall u (dist u v)).isPreconnected _ _
    ho isClosed_closure.isOpen_compl hs ⟨u,hu',hu⟩ ⟨v,hv',h v hv' hv⟩
  exact hh (subset_closure hw)

variable [Fintype ι] {K : Finset ℂ}

theorem Position.covers (h : Position p z X s) (hK : Net (frontier F) s K) (ho : IsOpen F)
    (hE : ∀ i ∈ X, i ∈ E ↔ z i ∈ F) :
    Covers p E X (K.image (digits s)) 40 := by
  intro i hi hx j hj hy he
  have ha := (hE i hx).mp hi
  have hb := mt (hE j hy).mpr (Finset.mem_compl.mp hj)
  obtain ⟨u,hu,hd⟩ := between ho ha hb
  obtain ⟨v,hv,hv'⟩ := hK u hu
  exact ⟨_,Finset.mem_image.mpr ⟨v,hv,rfl⟩,h.near hx (u := v)
    (by linarith only [hd,hv',dist_triangle (z i) u v,h.size _ hx _ hy he,h.pos])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
