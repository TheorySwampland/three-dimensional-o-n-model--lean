module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Collar.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At positive time, the unit band of a cone envelope and
the measured sites of the plane separate the inner and outer
ends. The shell and the plane fit two graphs in the same frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar

open Finset StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat Cut Step)
open Equator.Prior.Sheet (Covered Graph)
open Equator.Prior.Volume (flat_union flat_time mem_layer)

variable {P Z A B : Finset Sweep.Site} {a : Site → ℝ} {r : ℝ} {n : ℕ} {x : Site}

def shell (hp : P.Nonempty) (a : Site → ℝ) (n : ℕ) (r : ℝ) : Finset Site :=
  (box n).filter fun x => 0 < x 0 ∧ |height hp a (r+2) x| ≤ 1

theorem mem_shell {hp : P.Nonempty} :
    x ∈ shell hp a n r ↔ x ∈ box n ∧ 0 < x 0 ∧ |height hp a (r+2) x| ≤ 1 := mem_filter

theorem covered (hp : P.Nonempty) (a : Site → ℝ) (n : ℕ) (r : ℝ) :
    Covered 2 1 (flat (layer n) ∪ shell hp a n r) := by
  let f (u v : ℝ) := -floorAt hp a (r+2) u v
  have hf : ∀ u v s t, |f u v - f s t| ≤ 1*(|u-s|+|v-t|) := by
    intro u v s t
    have h := slope hp a (r+2) s t u v
    rw [abs_sub_comm s,abs_sub_comm t] at h
    unfold f
    exact abs_le.mpr ⟨by linarith only [slope hp a (r+2) u v s t],by linarith only [h]⟩
  have hz : ∀ u v s t : ℝ, |(0:ℝ) - 0| ≤ 1*(|u-s| + |v-t|) := by
    intro u v s t
    simp only [sub_zero,abs_zero,one_mul]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨![Graph.upright (fun _ _ => 0) hz,Graph.upright f hf],fun x hx => ?_⟩
  rcases mem_union.mp hx with h|h
  · exact ⟨0,Graph.near_upright.mpr (by simp [flat_time h])⟩
  obtain ⟨_,hp₀,h₁⟩ := mem_shell.mp h
  have h₀ : 0 ≤ (x 0 : ℝ) := by exact_mod_cast hp₀.le
  rw [height,abs_of_nonneg h₀] at h₁
  refine ⟨1,Graph.near_upright.mpr ?_⟩
  simpa only [f,sub_neg_eq_add] using h₁

structure Band (P A B : Finset Sweep.Site) (a : Site → ℝ) (r : ℝ) : Prop where
  width : ∀ i ∈ P, 128 ≤ a (place i)
  near : ∀ i ∈ A, close P a r (place i)
  far : ∀ i ∈ B, ¬ close P a (r+4) (place i)

namespace Band

variable (h : Band P A B a r) (hp : P.Nonempty)
include h

theorem low {i} (hi : i ∈ A) : height hp a (r+2) (place i) < -1 := by
  obtain ⟨p,hh,he⟩ := h.near i hi
  linarith only [he,h.width p hh,height_le hp a (r+2) (place i) hh]

theorem high {i} (hi : i ∈ B) : 1 < height hp a (r+2) (place i) := by
  obtain ⟨p,hh,he⟩ := origin hp a (r+2) (place i)
  have hx : (r+4)*a (place p) < path (place i) p :=
    lt_of_not_ge fun h' => h.far i hi ⟨p,hh,h'⟩
  linarith only [he,h.width p hh,hx]

theorem cut (hz : Disjoint Z A) (hz' : Disjoint Z B) (hab : Disjoint A B)
    (hu : Z ∪ A ∪ B = layer n) : Cut n Z A B (shell hp a n r) := by
  refine ⟨hz,hz',hab,hu,filter_subset ..,fun _ h => (mem_shell.mp h).2.1,
    fun i hi j hj hpath => ?_⟩
  have hs (x : Site) (ht : Relation.ReflTransGen (Step n (flat Z ∪ shell hp a n r)) (place i) x) :
      height hp a (r+2) x < -1 := by
    induction ht with
    | refl => exact h.low hp hi
    | @tail x y _ ht ih =>
      have h₁ := height_step hp a (r+2) ht.2.2
      obtain ⟨hy,h₀,hout⟩ := ht.2.1
      rcases h₀.eq_or_lt with he|he
      · have hm : y ∈ flat (layer n) := mem_layer.mpr ⟨hy,he.symm⟩
        rw [← hu,flat_union,flat_union] at hm
        rcases mem_union.mp hm with h'|h'
        · rcases mem_union.mp h' with hz|ha
          · exact (hout (mem_union_left _ hz)).elim
          obtain ⟨p,hp',rfl⟩ := mem_image.mp ha
          exact h.low hp hp'
        obtain ⟨p,hp',rfl⟩ := mem_image.mp h'
        linarith only [h.high hp hp',ih,h₁]
      by_contra! h₂
      exact hout (mem_union_right _ (mem_shell.mpr
        ⟨hy,he,abs_le.mpr ⟨h₂,by linarith only [h₁,ih]⟩⟩))
  linarith only [h.high hp hj,hs _ hpath]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar
end
