module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Wall.Geometry

/-! Control each occurrence separately, even for a repeated center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation
open Collision.Ring (Wall)

variable {δ δ' : ℝ} {P Q X Y : List (Point 2)} {x p : Point 2} {k : ℕ}

theorem Close.mono (h : Close δ P X) (hle : δ ≤ δ') : Close δ' P X :=
  List.Forall₂.imp (fun _ _ hp => lt_of_lt_of_le hp hle) h

theorem Close.append (h : Close δ P X) (h' : Close δ Q Y) : Close δ (P ++ Q) (X ++ Y) :=
  List.rel_append h h'

theorem Close.split {A : List (Point 2)} (h : Close δ A (X ++ Y)) :
    ∃ P Q, A = P ++ Q ∧ Close δ P X ∧ Close δ Q Y :=
  ⟨A.take X.length, A.drop X.length, (List.take_append_drop _ _).symm,
    List.forall₂_take_append A X Y h, List.forall₂_drop_append A X Y h⟩

theorem Close.refl (hδ : 0 < δ) (X : List (Point 2)) : Close δ X X :=
  List.forall₂_same.mpr fun _ _ => (dist_self _).trans_lt hδ

theorem Close.mem (h : Close δ P X) (hp : p ∈ P) : ∃ x ∈ X, dist p x < δ := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  have hi : i.val < X.length := h.length_eq ▸ i.isLt
  exact ⟨_, List.get_mem X ⟨i.val, hi⟩, List.Forall₂.get h i.isLt hi⟩

theorem close_replicate_iff : Close δ P (List.replicate k x) ↔
    P.length = k ∧ ∀ p ∈ P, dist p x < δ := by
  constructor
  · intro h
    refine ⟨h.length_eq.trans List.length_replicate, fun p hp => ?_⟩
    obtain ⟨q,hq,hpq⟩ := h.mem hp
    rwa [(List.mem_replicate.mp hq).2] at hpq
  · rintro ⟨hl,hd⟩
    refine List.forall₂_of_length_eq_of_get (hl.trans List.length_replicate.symm)
      fun i hi hj => ?_
    simpa using hd _ (List.get_mem P ⟨i,hi⟩)

theorem Close.mirror (h : Close δ P X) (w : Wall) :
    Close δ (P.map w.mirror) (X.map w.mirror) := by
  simpa only [Close, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    w.mirror_isometry.dist_eq] using h

theorem close_exists (x : Point 2) (k : ℕ) (hδ : 0 < δ) :
    ∃ P : List (Point 2), P.Nodup ∧ Close δ P (List.replicate k x) := by
  have hi : (Metric.ball x δ).Infinite := infinite_of_mem_nhds x (Metric.ball_mem_nhds _ hδ)
  obtain ⟨s,hs,he⟩ := hi.exists_subset_card_eq k
  refine ⟨s.toList,s.nodup_toList,close_replicate_iff.mpr ⟨s.length_toList.trans he,?_⟩⟩
  exact fun _ hp => Metric.mem_ball.mp (hs (Finset.mem_toList.mp hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
