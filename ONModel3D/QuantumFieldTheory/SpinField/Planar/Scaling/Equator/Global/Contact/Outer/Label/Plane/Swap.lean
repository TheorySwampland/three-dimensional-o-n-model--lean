module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Ring

/-! Exchanging the two registers turns a right redraw into a left redraw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Matrix MeasureTheory Redraw UniqueCFT.Entropy

section Ring

variable {U V I J : Type} [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq J]

def ringLeft (u : U → I) (p : U × V → ℝ) : ℝ :=
  ∑ x, |p x - redrawLeft u (fun a => ∑ b, p (a,b)) p x|

theorem ringError_eq_ringLeft (u : U → I) (v : V → J) (p : U × V → ℝ) :
    ringError u v p = ringLeft u p + ringLeft v (fun w => p w.swap) := by
  unfold ringError ringLeft
  congr 1
  exact (Equiv.prodComm U V).sum_comp (fun w =>
    |p w.swap - redrawLeft v (fun b => ∑ a, p (a,b)) (fun w => p w.swap) w|)

omit [DecidableEq J] in
theorem ringLeft_unit (u : U → I) (p : U × V → ℝ) :
    let P : Matrix (U × V) Unit ℝ := .of fun x _ => p x
    ringLeft u p = ∑ z, ∑ x, |P x z - redrawLeft u (left P) (P.col z) x| := by
  let P : Matrix (U × V) Unit ℝ := .of fun x _ => p x
  change ringLeft u p = ∑ z, ∑ x, |P x z - redrawLeft u (left P) (P.col z) x|
  have hm : left P = fun a => ∑ b, p (a,b) := by
    funext a
    simp only [left, P, Fintype.sum_unique, Matrix.of_apply]
  have hc (z : Unit) : P.col z = p := rfl
  simp_rw [hm, hc]
  simp only [ringLeft, Fintype.sum_unique, P, Matrix.of_apply]

end Ring

private theorem rightError_eq_leftError {X U Y V J Z W : Type}
    [Fintype X] [Fintype U] [Fintype Y] [Fintype V] [Fintype Z] [Fintype W]
    [DecidableEq V] [DecidableEq J]
    (a : Y × V → J) (P : Matrix ((X × U) × (Y × V)) Z ℝ)
    (Q : Matrix ((Y × V) × (X × U)) W ℝ) (e : Z ≃ W)
    (h : ∀ x y z, Q (y,x) (e z) = P (x,y) z) :
    rightError a P = leftError a Q := by
  have hm : left Q = right P := by
    funext y
    rw [left, right, ← e.sum_comp (fun w => ∑ x, Q (y,x) w)]
    simp only [h]
  rw [rightError, leftError, ← e.sum_comp (fun w =>
    ∑ x, |Q x w - redrawLeft (tag a) (left Q) (Q.col w) x|)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (Equiv.prodComm (X × U) (Y × V)).sum_comp (fun x =>
    |Q x (e z) - redrawLeft (tag a) (left Q) (Q.col (e z)) x|)]
  refine Finset.sum_congr rfl fun ⟨x,y⟩ _ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, redrawLeft, redrawRight, hm, Matrix.col_apply, h]

namespace Plane

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem cylinder_cast {α : Type*} {F G : Finset α} (h : F = G) (x : Pattern F) :
    cylinder (cast (congrArg Pattern h) x) = cylinder x := by
  cases h
  rfl

variable {α : Type} [DecidableEq α] {s t S T : Finset α} {J : Type} [DecidableEq J]

theorem right_swap (a : Pattern t × Pattern (T \ t) → J)
    (μ : ProbabilityMeasure (α → Bool)) (D : Finset α)
    (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    rightError a (array μ D hs ht hd) = leftError a (array μ D ht hs hd.symm) := by
  let h : D \ (S ∪ T) = D \ (T ∪ S) := congrArg (fun F => D \ F) (Finset.union_comm S T)
  let e := Equiv.cast (congrArg Pattern h)
  apply rightError_eq_leftError a _ _ e
  rintro ⟨x,u⟩ ⟨y,v⟩ z
  have hz : cylinder (e z) = cylinder z := cylinder_cast h z
  rw [array_apply, array_apply, hz, Set.inter_comm (cylinder y ∩ cylinder v)]

end Plane
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
