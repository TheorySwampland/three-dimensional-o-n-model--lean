module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Insert
import Mathlib.Tactic.Ring

/-! Expand the two halves of a rectangle. Contracting the two central
indices joins the matching left and right corners. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

namespace Frame

variable {A X R U G : Type} [Fintype A] [Fintype R] [Fintype G]

def quad (F : A → X → R → ℝ) (x y : X) (t u : R) : ℝ :=
  ∑ a, F a x t * F a y u

def panel (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)
    (x y : X) (t : (X × X) × U) (u : (R × R) × G) : ℝ :=
  ∑ z : R × R, quad F t.1.1 x z.1 u.1.1 * quad F t.1.2 y z.2 u.1.2 * M (t.2,u.2) z

variable (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)

private theorem pair_sum {I J : Type} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ p : I × J, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..

omit [Fintype G] in
theorem panel_eq (x y : X) (t : (X × X) × U) (u : (R × R) × G) :
    panel F M x y t u =
      ∑ a : A × A, F a.1 x u.1.1 * F a.2 y u.1.2 *
        extend F M t (a.1,a.2,u.2) := by
  unfold panel quad
  simp only [pair_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [extend,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def entry (x y : X × X) (t t' : (X × X) × U) (z : (R × R) × G)
    (p : (A × A) × (A × A)) : ℝ :=
  (F p.1.1 x.1 z.1.1 * F p.1.2 y.1 z.1.2 * extend F M t (p.1.1,p.1.2,z.2)) *
  (F p.2.1 x.2 z.1.1 * F p.2.2 y.2 z.1.2 * extend F M t' (p.2.1,p.2.2,z.2))

omit [Fintype A] in
private theorem entry_eq (x y : X × X) (t t' : (X × X) × U) (p : (A × A) × (A × A)) :
    (∑ z, entry F M x y t t' z p) =
      ∑ g, close F x (p.1.1,p.2.1) * close F y (p.1.2,p.2.2) *
        extend F M t (p.1.1,p.1.2,g) * extend F M t' (p.2.1,p.2.2,g) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold close
  rw [pair_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold entry
  ring

theorem split_eq (x y : X × X) (t t' : (X × X) × U) :
    (∑ z, panel F M x.1 y.1 t z * panel F M x.2 y.2 t' z) =
      split (close F) (extend F M) (x,y) (t,t') := by
  calc
    _ = ∑ z, ∑ p, entry F M x y t t' z p := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [panel_eq,panel_eq,pair_sum]
      rfl
    _ = _ := by
      rw [Finset.sum_comm,← (Equiv.prodProdProdComm A A A A).sum_comp]
      simp only [entry_eq]
      simp only [Fintype.sum_prod_type,Equiv.prodProdProdComm_apply,split]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
