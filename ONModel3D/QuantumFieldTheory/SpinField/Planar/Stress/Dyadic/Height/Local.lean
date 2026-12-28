module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! # Private terms in a height field

After fixing the offset, the coefficients meeting disjoint groups of
windows are independent. Each finite group uses only finitely many
heights and at least one plateau coefficient covers each point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open Critical (mem_box_norm)
open ProbabilityTheory

def active (x : Point 2) : Finset Site :=
  ((box 5).image (nearest x + ·)).filter fun j => window (x - embed j) ≠ 0

theorem mem_active {x : Point 2} {j : Site} :
    j ∈ active x ↔ window (x - embed j) ≠ 0 := by
  rw [active, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  refine Finset.mem_image.mpr ⟨j-nearest x, term_support x (j-nearest x) ?_, by abel⟩
  rw [map_sub, Root.phase, show x - embed (nearest x) - (embed j - embed (nearest x)) =
    x - embed j by abel]
  exact h

theorem card_active (x : Point 2) : (active x).card ≤ (box 5).card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem nearest_active (x : Point 2) : nearest x ∈ active x :=
  mem_active.mpr (by rw [plateau]; exact one_ne_zero)

theorem active_lt {x : Point 2} {j : Site} (hj : j ∈ active x) : ‖x - embed j‖ < 4 :=
  (Scaling.Collision.norm_le_radius _).trans_lt
    (lt_of_not_ge (fun h => mem_active.mp hj (window_zero h)))

theorem active_disjoint {x y : Point 2} (h : 8 ≤ ‖x-y‖) :
    Disjoint (active x) (active y) := by
  refine Finset.disjoint_left.mpr fun j hj hk => ?_
  have hd := dist_triangle_right x y (embed j)
  simp only [dist_eq_norm] at hd
  linarith [active_lt hj,active_lt hk]

theorem value_eq_active (b : Table) (x : Point 2) :
    value b x = 1 + amplitude * ∑ j ∈ active x, (b j).val * window (x - embed j) := by
  rw [value_eq_sum, tsum_eq_sum (s := active x)]
  intro j hj
  exact mul_eq_zero_of_right _ (by_contra fun h => hj (mem_active.mpr h))

theorem value_depends (x : Point 2) :
    DependsOn (fun b => value b x) (active x : Set Site) := by
  intro b c h
  change value b x = value c x
  rw [value_eq_active, value_eq_active]
  apply congrArg (fun u : ℝ => 1 + amplitude * u)
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

def indices (V : Finset (Point 2)) : Finset Site := V.biUnion active

theorem card_indices (V : Finset (Point 2)) :
    (indices V).card ≤ V.card * (box 5).card := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
    (s := V) fun x _ => card_active x).trans ?_)
  simp

theorem disjoint_indices {V W : Finset (Point 2)}
    (h : ∀ x ∈ V, ∀ y ∈ W, 8 ≤ ‖x-y‖) :
    Disjoint (indices V) (indices W) := by
  refine Finset.disjoint_left.mpr fun j hj hk => ?_
  obtain ⟨x,hx,hx'⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨y,hy,hy'⟩ := Finset.mem_biUnion.mp hk
  exact Finset.disjoint_left.mp (active_disjoint (h x hx y hy)) hx' hy'

theorem independent_indices {V W : Finset (Point 2)}
    (h : ∀ x ∈ V, ∀ y ∈ W, 8 ≤ ‖x-y‖) :
    IndepFun (fun b : Table => fun j : ↥(indices V) => b j.val)
      (fun b : Table => fun j : ↥(indices W) => b j.val) uniform :=
  iIndepFun.indepFun_finset _ _ (disjoint_indices h) independent fun _ => measurable_pi_apply _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
