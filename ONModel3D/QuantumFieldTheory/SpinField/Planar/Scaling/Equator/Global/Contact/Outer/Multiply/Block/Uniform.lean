module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane.Swap
import Mathlib.Tactic.Ring

/-! Uniform high digits can be moved to the exterior without changing the
left redraw error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Finset Redraw

variable {Q H K Y I : Type} [Fintype Q] [Fintype H] [Fintype K] [Fintype Y]
    [DecidableEq K] [DecidableEq I]

omit [Fintype Y] in
private theorem mass_uniform_high (v : Q → I) (f : Q → ℝ) (i : I) (k : K) :
    mass (fun z : Q × (H × K) => (v z.1,z.2.2)) (fun z => f z.1) (i,k) =
      (Fintype.card H : ℝ) * mass v f i := by
  classical
  have hf : fiber (fun z : Q × (H × K) => (v z.1,z.2.2)) (i,k) =
      (fiber v i) ×ˢ ((univ : Finset H) ×ˢ {k}) := by
    ext ⟨q,h,k'⟩
    simp [eq_comm]
  rw [mass,hf,sum_product]
  simp only [sum_const,card_product,card_singleton,mul_one,card_univ,nsmul_eq_mul,← mul_sum,mass]

variable [Nonempty H] [Nonempty K]

theorem ringLeft_uniform_high (v : Q → I) (q0 : Q × Y → ℝ) :
    Label.ringLeft (fun z : Q × (H × K) => (v z.1,z.2.2))
      (fun p : (Q × (H × K)) × Y => q0 (p.1.1,p.2)) =
    Label.ringLeft v (fun p : Q × (H × K) × Y => q0 (p.1,p.2.2)) := by
  let a (z : Q × (H × K)) := (v z.1,z.2.2)
  let pL (p : (Q × (H × K)) × Y) := q0 (p.1.1,p.2)
  let pR (p : Q × (H × K) × Y) := q0 (p.1,p.2.2)
  let s (q : Q) := ∑ y, q0 (q,y)
  let c : ℝ := Fintype.card (H × K)
  have hH : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL (q : Q) (h : H) (k : K) (y : Y) :
      redrawLeft a (fun z => ∑ t, pL (z,t)) pL ((q,(h,k)),y) = redrawLeft v s q0 (q,y) := by
    change s q / mass a (fun z => s z.1) (v q,k) *
      mass a (fun z => q0 (z.1,y)) (v q,k) = _
    rw [show a = (fun z => (v z.1,z.2.2)) from rfl,
      mass_uniform_high (H := H) v s (v q) k,
      mass_uniform_high (H := H) v (fun z => q0 (z,y)) (v q) k]
    simp only [redrawLeft]
    calc
      _ = ((Fintype.card H : ℝ) / Fintype.card H) *
          (s q / mass v s (v q) * mass v (fun z => q0 (z,y)) (v q)) := by
        simp only [div_eq_mul_inv,mul_inv]
        ring
      _ = _ := by rw [div_self hH,one_mul]
  have hR (q : Q) : (∑ z : (H × K) × Y, pR (q,z)) = c * s q := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : H × K, s q) = c * s q
    simp only [sum_const,card_univ,nsmul_eq_mul,c]
  have hR' (q : Q) (h : H) (k : K) (y : Y) :
      redrawLeft v (fun z => ∑ t, pR (z,t)) pR (q,((h,k),y)) = redrawLeft v s q0 (q,y) := by
    simp only [redrawLeft,hR,pR]
    have hm : mass v (fun z => c * s z) (v q) = c * mass v s (v q) := by
      simp only [mass,mul_sum]
    rw [hm,mul_div_mul_left _ _ hc]
  change Label.ringLeft a pL = Label.ringLeft v pR
  unfold Label.ringLeft
  rw [← (Equiv.prodAssoc Q (H × K) Y).sum_comp (fun p =>
    |pR p - redrawLeft v (fun z => ∑ t, pR (z,t)) pR p|)]
  refine sum_congr rfl fun ⟨⟨q,h,k⟩,y⟩ _ => ?_
  change |pL ((q,(h,k)),y) - redrawLeft a _ pL ((q,(h,k)),y)| =
    |pR (q,((h,k),y)) - redrawLeft v _ pR (q,((h,k),y))|
  rw [hL,hR']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
