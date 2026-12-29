module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Join.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Reverse
import Mathlib.Tactic.Ring

/-! Joining two rectangular amplitudes sums the common wire and restores
the original interaction along the join. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open scoped Classical

variable {C : Type} [Fintype C]

private theorem rectWeight_join (p r q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)
    (x y : Wire q C) (t₀ u₀ : Wire p C) (t₁ u₁ : Wire r C)
    (P : RectField p q C) (Q : RectField r q C) :
    rectWeight (p+r) q V B E x y (Fin.append t₀ t₁) (Fin.append u₀ u₁) (Fin.append P Q) =
      ∑ w : Wire q C, rectWeight p q V B E x w t₀ u₀ P * rectWeight r q V B E w y t₁ u₁ Q := by
  let L := rectBulk p q V B P * (∏ j, E (P 0 j) (x j)) *
    (∏ i, E (P i 0) (t₀ i)) * (∏ i, E (P i (deep q)) (u₀ i))
  let R := rectBulk r q V B Q * (∏ j, E (Q (deep r) j) (y j)) *
    (∏ i, E (Q i 0) (t₁ i)) * (∏ i, E (Q i (deep q)) (u₁ i))
  let W (w : Wire q C) := (∏ j, E (P (deep p) j) (w j)) * (∏ j, E (Q 0 j) (w j))
  have hW : (∑ w, W w) = ∏ j, B (P (deep p) j) (Q 0 j) := by
    calc
      _ = ∑ w : Wire q C, ∏ j, E (P (deep p) j) (w j) * E (Q 0 j) (w j) :=
        Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib ..).symm
      _ = ∏ j, ∑ c, E (P (deep p) j) c * E (Q 0 j) c :=
        (Fintype.prod_sum (fun (j : Fin q.val) (c : C) => E (P (deep p) j) c * E (Q 0 j) c)).symm
      _ = _ := Finset.prod_congr rfl fun j _ => hE _ _
  have ht (j : Fin q.val) (a : Wire p C) (b : Wire r C) :
      (∏ i : Fin (p+r).val, E (Fin.append P Q i j) (Fin.append a b i)) =
        (∏ i, E (P i j) (a i)) * ∏ i, E (Q i j) (b i) := by
    change (∏ i : Fin (p.val+r.val), E (Fin.append P Q i j) (Fin.append a b i)) = _
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  have hwhole :
      rectWeight (p+r) q V B E x y (Fin.append t₀ t₁) (Fin.append u₀ u₁) (Fin.append P Q) =
        L*R*(∏ j, B (P (deep p) j) (Q 0 j)) := by
    have hx := congrArg (fun w : Wire q C => ∏ j, E (w j) (x j))
      (append_zero (p := p) (r := r) P Q)
    have hy := congrArg (fun w : Wire q C => ∏ j, E (w j) (y j))
      (append_deep (p := p) (r := r) P Q)
    calc
      _ = rectBulk (p+r) q V B (Fin.append P Q) *
          (∏ j, E (P 0 j) (x j)) * (∏ j, E (Q (deep r) j) (y j)) *
          ((∏ i, E (P i 0) (t₀ i)) * ∏ i, E (Q i 0) (t₁ i)) *
          ((∏ i, E (P i (deep q)) (u₀ i)) * ∏ i, E (Q i (deep q)) (u₁ i)) :=
        congrArg₂ (·*·)
          (congrArg₂ (·*·) (congrArg₂ (·*·) (congrArg₂ (·*·) rfl hx) hy) (ht 0 t₀ t₁))
          (ht (deep q) u₀ u₁)
      _ = _ := by
        rw [rectBulk_join]
        dsimp only [L,R]
        ring
  rw [hwhole,← hW,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold rectWeight
  dsimp only [L,R,W]
  ring

theorem rect_join (p r q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)
    (x y : Wire q C) (t₀ u₀ : Wire p C) (t₁ u₁ : Wire r C) :
    rect (p+r) q V B E x y (Fin.append t₀ t₁) (Fin.append u₀ u₁) =
      ∑ w : Wire q C, rect p q V B E x w t₀ u₀ * rect r q V B E w y t₁ u₁ := by
  let e : RectField p q C × RectField r q C ≃ RectField (p+r) q C :=
    Fin.appendEquiv p.val r.val
  let c := (Fintype.card (RectField p q C) : ℝ)⁻¹
  let d := (Fintype.card (RectField r q C) : ℝ)⁻¹
  let L (P : RectField p q C) (w : Wire q C) := rectWeight p q V B E x w t₀ u₀ P
  let R (Q : RectField r q C) (w : Wire q C) := rectWeight r q V B E w y t₁ u₁ Q
  have hcard : (Fintype.card (RectField (p+r) q C) : ℝ)⁻¹ = c*d := by
    rw [← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,mul_comm]
  have hsum :
      (∑ S, rectWeight (p+r) q V B E x y (Fin.append t₀ t₁) (Fin.append u₀ u₁) S) =
        ∑ P, ∑ Q, ∑ w, L P w * R Q w := by
    rw [← e.sum_comp (rectWeight (p+r) q V B E x y (Fin.append t₀ t₁) (Fin.append u₀ u₁)),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ =>
      rectWeight_join p r q V B E hE x y t₀ u₀ t₁ u₁ P Q
  unfold rect
  rw [hcard,hsum]
  change c*d*(∑ P, ∑ Q, ∑ w, L P w * R Q w) =
    ∑ w, (c * ∑ P, L P w) * (d * ∑ Q, R Q w)
  calc
    _ = c*d*(∑ w, ∑ P, ∑ Q, L P w * R Q w) := by
      congr 1
      calc
        _ = ∑ P, ∑ w, ∑ Q, L P w * R Q w :=
          Finset.sum_congr rfl fun P _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← mul_mul_mul_comm c d,Finset.sum_mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
