module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Band

/-! The local coefficients of both divergence and boundary terms.
The same stencil applies at every center, including both one-site
shifts of the velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement renaming step → unitStep

variable {n m H M : ℕ} {a : Spacing} {x : Fin n → Site}
    {v : Fin 3 → Site → ℝ} {y z : Site}

def term (a : Spacing) (χ : Site → ℝ) (v : Fin 3 → Site → ℝ) : Channel → Site → ℝ
  | .inl j, y => χ y * radial a v j y
  | .inr (i,j), y => edge a χ v i j y

def model (a : Spacing) (m : ℕ) :=
  term a (fun z => 1 - Contact.cut m z) (fun _ _ => 0)

def Plateau (a : Spacing) (H : ℕ) (x : Fin n → Site) (v : Fin 3 → Site → ℝ) : Prop :=
  ∀ i j y, y - x i ∈ box (H+1) → v j y = a.val * (x i j : ℝ)

theorem shift_plus {r : ℕ} (h : y - z ∈ box r) (i : Fin 3) :
    y + unitStep i - z ∈ box (r+1) := by
  rw [show y + unitStep i - z = y - z + unitStep i by abel]
  exact Displacement.add_mem h (Displacement.step_mem i)

theorem shift_minus {r : ℕ} (h : y - z ∈ box r) (i : Fin 3) :
    y - unitStep i - z ∈ box (r+1) := by
  rw [show y - unitStep i - z = y - z + -unitStep i by abel]
  exact Displacement.add_mem h (Displacement.negative_mem i)

theorem Plateau.radial_eq (hv : Plateau a H x v) {i : Fin n}
    (hy : y - x i ∈ box (H+1)) (j : Fin 3) :
    radial a v j y = radial a (fun _ _ => 0) j (y - x i) := by
  simp only [radial,hv i j y hy,Pi.sub_apply,Int.cast_sub,mul_sub,sub_zero]

theorem Layout.translated (p : Layout m H M x) (hv : Plateau a H x v)
    {i : Fin n} (hy : y - x i ∈ box H) (c : Channel) :
    term a (cut m M x) v c y = model a m c (y - x i) := by
  have h := box_le (Nat.le_succ H) hy
  rcases c with j|⟨k,j⟩
  · rw [model,term,term,p.cut_near h,hv.radial_eq h]
  have hp := shift_plus hy k
  have hm := shift_minus hy k
  rw [model,term,term,edge,edge,p.cut_near h,p.cut_near hp,p.cut_near hm,
    hv.radial_eq hp,hv.radial_eq hm,show y + unitStep k - x i = y - x i + unitStep k by abel,
    show y - unitStep k - x i = y - x i - unitStep k by abel]

theorem term_zero {χ : Site → ℝ} (a : Spacing) (v : Fin 3 → Site → ℝ)
    (hy : χ y = 0) (hp : ∀ i, χ (y + unitStep i) = 0)
    (hm : ∀ i, χ (y - unitStep i) = 0) (c : Channel) : term a χ v c y = 0 := by
  rcases c with j|⟨i,j⟩
  · rw [term,hy,zero_mul]
  exact edge_zero a χ v ((hp i).trans hy.symm) ((hm i).trans hy.symm) j

theorem Layout.support (p : Layout m H M x) (a : Spacing) (v : Fin 3 → Site → ℝ)
    (i : Fin n) (c : Channel) (hy : term a (cut m M x) v c y ≠ 0) :
    y - x i ∈ region m M := by
  have hu : y ∈ box (2*M+1) := by
    by_contra h
    apply hy
    exact term_zero a v (cut_outer m x p.pos (fun hz =>
      h (box_le (Nat.le_succ _) hz)))
      (fun k => by rw [cut,(Contact.inactive p.pos h k).1,zero_mul])
      (fun k => by rw [cut,(Contact.inactive p.pos h k).2,zero_mul]) c
  apply mem_sdiff.mpr
  constructor
  · have h := (norm_sub_le y (x i)).trans
      (add_le_add (mem_box_norm.mp hu) (mem_box_norm.mp (p.center i)))
    rw [← Nat.cast_add] at h
    exact mem_box_norm.mpr (h.trans (Nat.cast_le.mpr (by have := p.outer; have := p.wide; omega)))
  · intro hz
    apply hy
    have hr : m - 1 + 1 ≤ m := by have := p.positive; omega
    exact term_zero a v (cut_inner p.positive M (box_le (Nat.sub_le _ _) hz))
      (fun k => cut_inner p.positive M (box_le hr (shift_plus hz k)))
      (fun k => cut_inner p.positive M (box_le hr (shift_minus hz k))) c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
