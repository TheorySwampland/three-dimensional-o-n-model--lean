module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Corner.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Basic
import Mathlib.Tactic.Ring

/-! Express a square with four open faces as the Gram pairing of two
actual triangular amplitudes. The common index is the spin word on
the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Corner

variable (m : ℕ+) {C : Type}

abbrev Strict := {p : Fin m.val × Fin m.val // p.2 < p.1}

def fill (a : Wire m C) (p q : Strict m → C) : Field m C :=
  fun i j => if h : j < i then p ⟨(i,j),h⟩
    else if k : i < j then q ⟨(j,i),k⟩ else a i

def assemble : Wire m C × (Strict m → C) × (Strict m → C) ≃ Field m C where
  toFun x := fill m x.1 x.2.1 x.2.2
  invFun w := (fun i => w i i, fun s => w s.val.1 s.val.2, fun s => w s.val.2 s.val.1)
  left_inv := by
    rintro ⟨a,p,q⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun s => ?_) (funext fun s => ?_))
    · simp [fill]
    · simp [fill,s.property]
    simp [fill,s.property,s.property.not_gt]
  right_inv w := by
    funext i j
    change fill m (fun k => w k k) (fun s => w s.val.1 s.val.2)
      (fun s => w s.val.2 s.val.1) i j = w i j
    unfold fill
    split_ifs with h h'
    · rfl
    · rfl
    rw [le_antisymm (le_of_not_gt h') (le_of_not_gt h)]

theorem lower (a : Wire m C) (p q : Strict m → C) {i j : Fin m.val} (h : j ≤ i) :
    fill m a p p i j = fill m a p q i j := by
  simp only [fill,dite_eq_right (not_lt.mpr h)]

theorem upper (a : Wire m C) (p q : Strict m → C) {i j : Fin m.val} (h : j ≤ i) :
    fill m a q q i j = turn m (fill m a p q) i j := by
  rcases h.eq_or_lt with h|h
  · subst j
    simp [fill,turn]
  simp [fill,turn,h,h.not_gt]

theorem deep_ge (j : Fin m.val) : j ≤ deep m := by
  change j.val ≤ m.val-1
  omega

variable (V : C → ℝ) (B E : C → C → ℝ)

def half (x r : Wire m C) (w : Field m C) : ℝ :=
  weight m V B w * (∏ i, E (w i 0) (x i)) * (∏ j, E (w (deep m) j) (r j))

theorem half_congr (x r : Wire m C) {q w : Field m C}
    (h : ∀ i j, j ≤ i → q i j = w i j) : half m V B E x r q = half m V B E x r w := by
  unfold half
  rw [weight_congr m V B h]
  have hb (i : Fin m.val) : q i 0 = w i 0 := h i 0 (Fin.zero_le i)
  have hr (i : Fin m.val) : q (deep m) i = w (deep m) i := h _ i (deep_ge m i)
  simp only [hb,hr]

theorem half_pair (hV : ∀ z, 0 ≤ V z) (x y t u : Wire m C)
    (a : Wire m C) (p q : Strict m → C) :
    half m V B E t y (fill m a p p) * half m V B E x u (fill m a q q) =
      rectWeight m m V B E x y t u (fill m a p q) := by
  rw [half_congr m V B E t y (fun _ _ h => lower m a p q h),
    half_congr m V B E x u (fun _ _ h => upper m a p q h)]
  unfold half
  let w := fill m a p q
  change weight m V B w * _ * _ * (weight m V B (turn m w) * _ * _) =
    bulk m V B w * (∏ j, E (w 0 j) (x j)) * (∏ j, E (w (deep m) j) (y j)) *
      (∏ i, E (w i 0) (t i)) * (∏ i, E (w i (deep m)) (u i))
  rw [← weight_pair m V B hV w]
  simp only [turn,w]
  ring

variable [Fintype C]

def blade (a x r : Wire m C) : ℝ :=
  Real.sqrt ((Fintype.card (Field m C) : ℝ)⁻¹) *
    ∑ p : Strict m → C, half m V B E x r (fill m a p p)

theorem factor (hV : ∀ z, 0 ≤ V z) (x y t u : Wire m C) :
    rect m m V B E x y t u =
      ∑ a, blade m V B E a t y * blade m V B E a x u := by
  unfold rect
  rw [← (assemble m (C := C)).sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold blade
  rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _,
    Real.mul_self_sqrt (by positivity), Fintype.sum_prod_type, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => (half_pair m V B E hV x y t u a p q).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Corner
end
