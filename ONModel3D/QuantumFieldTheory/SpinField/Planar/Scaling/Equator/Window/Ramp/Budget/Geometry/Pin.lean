module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Count
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cell
import Mathlib.Tactic.Linarith

/-! Count the unpinned sites lost near the exact record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {V D : Finset Site} {c x y : Site} {R w : ℕ}

private def tube (V : Finset Site) (w : ℕ) (i : Fin 3) (z : ℤ) :=
  (Icc (z-8*w) (z+8*w)).biUnion fun n => V.filter fun x => x i = n

private theorem tube_card (hR : 1 ≤ R) (hw : 1 ≤ w) (hv : V ⊆ move c (box (2*R)))
    (i : Fin 3) (z : ℤ) : (tube V w i z).card ≤ 17 * w * (5*R)^2 := by
  have he : (Icc (z-8*(w:ℤ)) (z+8*w)).card ≤ 17*w := by rw [Int.card_Icc]; omega
  exact (card_biUnion_le_card_mul _ _ _ (fun n _ => Bridge.slab_card hv i n)).trans
    (Nat.mul_le_mul he (Nat.pow_le_pow_left (by omega) _))

private def faces (V : Finset Site) (w : ℕ) (e : Site × Site) :=
  univ.biUnion fun i : Fin 3 => tube V w i (e.1 i) ∪ tube V w i (e.2 i)

private theorem faces_card (hR : 1 ≤ R) (hw : 1 ≤ w) (hv : V ⊆ move c (box (2*R)))
    (e : Site × Site) : (faces V w e).card ≤ 30000 * R^2 * w := by
  unfold faces
  refine (card_biUnion_le_card_mul _ _ _
    (fun i _ => (card_union_le _ _).trans (Nat.add_le_add
      (tube_card hR hw hv i (e.1 i)) (tube_card hR hw hv i (e.2 i))))).trans ?_
  rw [card_univ,Fintype.card_fin]
  exact le_trans (b := 2550 * R^2 * w) (le_of_eq (by ring))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

private theorem near_face (hx : x ∈ V) {e : Site × Site}
    (ho : x ∉ rect e) (hy : y ∈ rect e) (hd : dist x y ≤ 8*(w:ℝ)) :
    x ∈ faces V w e := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt mem_rect.mpr ho)
  have hu := (dist_pi_le_iff (by positivity : 0 ≤ 8*(w:ℝ))).mp hd i
  rw [Int.dist_eq] at hu
  have h := abs_le.mp (show |x i - y i| ≤ 8*(w:ℤ) by exact_mod_cast hu)
  have hh := mem_rect.mp hy i
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr ?_⟩
  rcases not_and_or.mp hi with hi|hi
  · exact Or.inl (mem_biUnion.mpr ⟨x i,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hx,rfl⟩⟩)
  exact Or.inr (mem_biUnion.mpr ⟨x i,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hx,rfl⟩⟩)

theorem pinned_volume (g : Gap c R D) (T : Finset (Site × Site))
    (hR : 1 ≤ R) (hw : 1 ≤ w) :
    (((belt g \ core g (T.biUnion rect) w) \ T.biUnion rect).card : ℝ) ≤
      30000 * T.card * (R:ℝ)^2 * w := by
  have hv : belt g ⊆ move c (box (2*R)) := by
    refine Subset.trans ?_ (Bridge.band_cover g)
    exact sdiff_subset_sdiff (ball_mono (sub_le_self _ (by linarith [g.width_pos])))
      (ball_mono (le_add_of_nonneg_right (by linarith [g.width_pos])))
  have hs : (belt g \ core g (T.biUnion rect) w) \ T.biUnion rect ⊆
      T.biUnion (faces (belt g) w) := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hc⟩ := mem_sdiff.mp hx
    have he : ¬ ∀ y ∈ T.biUnion rect, 8*(w:ℝ) < dist x y :=
      fun h => hc (mem_filter.mpr ⟨hx,h⟩)
    push Not at he
    obtain ⟨y,hy,hd⟩ := he
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨e,he,near_face hx
      (fun ht => ho (mem_biUnion.mpr ⟨e,he,ht⟩)) hy hd⟩
  have hb := (card_le_card hs).trans
    (card_biUnion_le_card_mul _ _ _ (fun e _ => faces_card hR hw hv e))
  exact_mod_cast hb.trans_eq (show T.card * (30000 * R^2 * w) =
    30000 * T.card * R^2 * w by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
