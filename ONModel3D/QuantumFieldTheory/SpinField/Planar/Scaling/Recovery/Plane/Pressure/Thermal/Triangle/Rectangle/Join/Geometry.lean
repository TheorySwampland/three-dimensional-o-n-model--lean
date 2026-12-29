module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Basic
import Mathlib.Tactic.Ring

/-! Appending two fields joins exactly one additional row of bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open scoped Classical

variable {C : Type}

private theorem val_next {p : ℕ} [NeZero p] (i : Fin p) (h : i.val+1 < p) :
    (i+1).val = i.val+1 := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Fin.val_add_one_of_lt
    change i.val < n
    change i.val+1 < n+1 at h
    omega

theorem append_zero {p r : ℕ+} (P : Wire p C) (Q : Wire r C) :
    Fin.append P Q (0 : Fin (p+r).val) = P 0 := by
  have h : (0 : Fin (p+r).val) = Fin.castAdd r.val (0 : Fin p.val) := Fin.ext (by simp)
  rw [h,Fin.append_left]

theorem append_deep {p r : ℕ+} (P : Wire p C) (Q : Wire r C) :
    Fin.append P Q (deep (p+r)) = Q (deep r) := by
  have h : deep (p+r) = Fin.natAdd p.val (deep r) := by
    apply Fin.ext
    change p.val+r.val-1 = p.val+(r.val-1)
    have := r.pos
    omega
  rw [h,Fin.append_right]

private theorem through_join (p r q : ℕ+) (B : C → C → ℝ)
    (P : RectField p q C) (Q : RectField r q C) :
    rectThrough (p+r) q B (Fin.append P Q) = rectThrough p q B P * rectThrough r q B Q *
      ∏ j, B (P (deep p) j) (Q 0 j) := by
  let : NeZero (p.val+r.val) := ⟨by have := p.pos; omega⟩
  let W : Fin (p.val+r.val) → Wire q C := Fin.append P Q
  let f (i : Fin (p.val+r.val)) :=
    ∏ j, if i.val+1 < p.val+r.val then B (W i j) (W (i+1) j) else 1
  let g (i : Fin p.val) := ∏ j, if i.val+1 < p.val then B (P i j) (P (i+1) j) else 1
  let h (i : Fin r.val) := ∏ j, if i.val+1 < r.val then B (Q i j) (Q (i+1) j) else 1
  let seam := ∏ j, B (P (deep p) j) (Q 0 j)
  have hleft (i : Fin p.val) : f (Fin.castAdd r.val i) = g i * if i = deep p then seam else 1 := by
    have hi : (Fin.castAdd r.val i).val + 1 < p.val+r.val := by
      change i.val + 1 < p.val+r.val
      have := r.pos
      have := i.isLt
      omega
    by_cases hb : i.val+1 < p.val
    · have hn : i ≠ deep p := by
        intro he
        rw [he] at hb
        change p.val-1+1 < p.val at hb
        have := p.pos
        omega
      have he : Fin.castAdd r.val i + (1 : Fin (p.val+r.val)) = Fin.castAdd r.val (i+1) := by
        apply Fin.ext
        rw [val_next _ hi]
        change i.val+1 = (i+1).val
        exact (val_next i hb).symm
      simp only [f,g,ite_eq_left hi,ite_eq_left hb,ite_eq_right hn,mul_one,he,W,Fin.append_left]
    · have hd : i = deep p := by
        apply Fin.ext
        change i.val = p.val-1
        have := i.isLt
        omega
      have he : Fin.castAdd r.val i + (1 : Fin (p.val+r.val)) = Fin.natAdd p.val (0 : Fin r.val) := by
        apply Fin.ext
        rw [val_next _ hi]
        change i.val+1 = p.val+(0 : Fin r.val).val
        have := i.isLt
        simp only [Fin.val_zero,Nat.add_zero]
        omega
      rw [show g i = 1 by simp only [g,ite_eq_right hb,Finset.prod_const_one],ite_eq_left hd,one_mul]
      simp only [f,ite_eq_left hi,he,W,Fin.append_left,Fin.append_right]
      rw [hd]
  have hright (i : Fin r.val) : f (Fin.natAdd p.val i) = h i := by
    have hp : (Fin.natAdd p.val i).val+1 < p.val+r.val ↔ i.val+1 < r.val := by
      change p.val+i.val+1 < p.val+r.val ↔ i.val+1 < r.val
      omega
    by_cases hb : i.val+1 < r.val
    · have he : Fin.natAdd p.val i + (1 : Fin (p.val+r.val)) = Fin.natAdd p.val (i+1) := by
        apply Fin.ext
        rw [val_next _ (hp.mpr hb)]
        change p.val+i.val+1 = p.val+(i+1).val
        rw [val_next i hb]
        omega
      simp only [f,h,ite_eq_left (hp.mpr hb),ite_eq_left hb,he,W,Fin.append_right]
    · simp only [f,h,ite_eq_right (fun hh => hb (hp.mp hh)),ite_eq_right hb]
  change (∏ i : Fin (p.val+r.val), f i) = (∏ i, g i) * (∏ i, h i) * seam
  rw [Fin.prod_univ_add]
  simp only [hleft,hright,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem rectBulk_join (p r q : ℕ+) (V : C → ℝ) (B : C → C → ℝ)
    (P : RectField p q C) (Q : RectField r q C) :
    rectBulk (p+r) q V B (Fin.append P Q) = rectBulk p q V B P * rectBulk r q V B Q *
      ∏ j, B (P (deep p) j) (Q 0 j) := by
  have hV : (∏ i : Fin (p+r).val, ∏ j, V (Fin.append P Q i j)) =
      (∏ i, ∏ j, V (P i j)) * ∏ i, ∏ j, V (Q i j) := by
    change (∏ i : Fin (p.val+r.val), ∏ j, V (Fin.append P Q i j)) = _
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  have hT : rectThrough q (p+r) B (fun j i => Fin.append P Q i j) =
      rectThrough q p B (fun j i => P i j) * rectThrough q r B (fun j i => Q i j) := by
    unfold rectThrough
    change (∏ j : Fin q.val, ∏ i : Fin (p.val+r.val),
      if j.val+1 < q.val then B (Fin.append P Q i j) (Fin.append P Q i (j+1)) else 1) = _
    simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,Finset.prod_mul_distrib]
  calc
    _ = ((∏ i, ∏ j, V (P i j)) * ∏ i, ∏ j, V (Q i j)) *
        rectThrough (p+r) q B (Fin.append P Q) *
        rectThrough q (p+r) B (fun j i => Fin.append P Q i j) :=
      congrArg (fun a => a * rectThrough (p+r) q B (Fin.append P Q) *
        rectThrough q (p+r) B (fun j i => Fin.append P Q i j)) hV
    _ = _ := by
      rw [through_join,hT]
      unfold rectBulk
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
