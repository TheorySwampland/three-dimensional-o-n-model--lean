module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Combine

/-! The order of protected chains in a legal family persists when the protection is reduced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes children mem_children Evaluates)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {w z : Network.Flow.Family} {R A B : ℝ} {i j : Item}

theorem weaken_inside (hA : 1 ≤ A) (hB : A ≤ B) (hR : 1 ≤ R)
    (h : Within B R i j) : Within A R i j := by
  have he : j.hole B ≤ j.hole A := by
    cases j with
    | inl _ => exact le_rfl
    | inr x => exact div_le_div_of_nonneg_left x.2.1.property.le (zero_lt_one.trans_le hA) hB
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (i.last_pos hR).le)).trans_lt
    (h.trans_le he)

theorem weaken_apart (hB : A ≤ B) (hR : 1 ≤ R) (h : Apart B R i j) : Apart A R i j :=
  (add_le_add (mul_le_mul_of_nonneg_right hB (i.last_pos hR).le)
    (mul_le_mul_of_nonneg_right hB (j.last_pos hR).le)).trans_lt h

theorem weaken_legal (hA : 1 ≤ A) (hB : A ≤ B) (hR : 1 ≤ R)
    (h : Legal B R w.2) : Legal A R w.2 := by
  intro i j hij
  rcases h hij with ht|ht|ht
  · exact Or.inl (weaken_apart hB hR ht)
  · exact Or.inr (Or.inl (weaken_inside hA hB hR ht))
  exact Or.inr (Or.inr (weaken_inside hA hB hR ht))

theorem orders (hA : 1 ≤ A) (hB : A ≤ B) (hR : 1 ≤ R) (h : Legal B R w.2)
    (hi : i ∈ nodes w) (hj : j ∈ nodes w) : Within A R i j ↔ Within B R i j := by
  refine ⟨fun ht => ?_,weaken_inside hA hB hR⟩
  obtain ⟨a,rfl⟩ := mem_nodes.mp hi
  obtain ⟨b,rfl⟩ := mem_nodes.mp hj
  have hn : a ≠ b := by
    intro he
    subst b
    exact (lt_irrefl _ (Tree.smaller hA hR ht))
  rcases h hn with he|he|he
  · exact (Tree.exclusion hA hR (weaken_apart hB hR he) ht).elim
  · exact he
  exact (lt_asymm (Tree.smaller hA hR ht)
    (Tree.smaller hA hR (weaken_inside hA hB hR he))).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
