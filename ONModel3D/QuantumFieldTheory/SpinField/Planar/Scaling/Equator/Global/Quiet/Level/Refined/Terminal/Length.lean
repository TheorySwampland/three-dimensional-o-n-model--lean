module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Motion
import Mathlib.Tactic.Ring

/-! A bound on the clipped perimeter at resolutions finer than the clipping disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric
open Refined.Boundary (Net)

variable {E F : Set ℂ} {s a b t r R x y u v : ℝ} {z w c p : ℂ}


theorem family_net (K : Finset (ℂ × ℝ)) (p : ℂ) (hs : 0 < s) (hr : s ≤ R) :
    ShortAt ((⋃ i ∈ K, sphere i.1 i.2) ∩ closedBall p R) s (K.card*(20*R)) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨∅,?_,by simp⟩
    intro z hz
    simp at hz
  | @insert i K hi ih =>
    refine ((sphere_net i.1 p i.2 hs hr).union ih hs).mono ?_ ?_
    · intro z hz
      obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.mp hz.1
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact .inl ⟨hz',hz.2⟩
      exact .inr ⟨mem_iUnion₂.mpr ⟨j,hj,hz'⟩,hz.2⟩
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

theorem short_inter {K : Finset (ℂ × ℝ)} (p : ℂ) (hs : 0 < s) (hr : s ≤ R)
    (he : frontier E ⊆ ⋃ i ∈ K, sphere i.1 i.2) :
    ShortAt (frontier (ball p R ∩ E)) s (((K.card:ℝ)+1)*(20*R)) := by
  have hc := (sphere_net p p R hs hr).union (family_net K p hs hr) hs
  refine hc.mono ?_ (le_of_eq (by ring))
  intro z hz
  have hi := closure_ball_subset_closedBall (closure_mono inter_subset_left
    (frontier_subset_closure hz))
  rcases frontier_inter_subset _ _ hz with h|h
  · exact .inl ⟨frontier_ball_subset_sphere h.1,hi⟩
  exact .inr ⟨he h.2,hi⟩

theorem Rim.short {n : ℕ} {C h : ℝ} (e : Rim n C h E) (p : ℂ) (hs : 0 < s) (hr : s ≤ R) :
    ShortAt (frontier (ball p R ∩ E)) s (((n:ℝ)+1)*(20*R)) := by
  obtain ⟨K,hK,he,_⟩ := e.circles
  exact (short_inter p hs hr he).mono Subset.rfl
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hK) le_rfl)
      (mul_nonneg (by norm_num) (hs.le.trans hr)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
