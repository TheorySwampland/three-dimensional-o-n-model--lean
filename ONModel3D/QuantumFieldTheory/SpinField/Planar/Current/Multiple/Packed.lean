module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector

/-!
# Several magnetic pairs and one active pair

Every current position carries a determinant of two spins with its own
direction and half-width. Any chosen pair can be read in its own radial
space. All other points form a fixed exterior vector there.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function
open Current.SpinOne (spinState)

variable {K : Kernel 2} {Δ B q t : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]

/-- The factor of one determinant at half-width h. -/
def strength (Δ B h : ℝ) : ℝ := (2 * h) ^ (2 * Δ - 2) / (8 * Real.pi * B)

/-- Both the side of an end and the order of the two colors. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The color of an end for a given order of the pair. -/
def color (s b : Bool) : Fin 2 := if b = s then 1 else 0

omit [Fintype C] [Fintype S] [DecidableEq C] in
/-- Colors of all ends and of the remaining spins. -/
def labels (s : C → Bool) (l : S → Fin 2) : (C × Bool) ⊕ S → Fin 2 :=
  Sum.elim (fun p => color (s p.1) p.2) l

/-- Positions of all ends and of the remaining spins. -/
def ends (v : C → Point 2) (w : C → ℝ) (x : C ⊕ S → Point 2) : (C × Bool) ⊕ S → Point 2 :=
  Sum.elim (fun p => x (Sum.inl p.1) + (sign p.2 * w p.1) • v p.1) (fun s => x (Sum.inr s))

/-- Replace every current by its determinant. -/
def packed (K : Kernel 2) (Δ B : ℝ) (v : C → Point 2) (w : C → ℝ)
    (l : S → Fin 2) (x : C ⊕ S → Point 2) : ℝ :=
  (∏ c, strength Δ B (w c)) *
    ∑ s : C → Bool, (∏ c, sign (s c)) * word K (labels s l) (ends v w x)

/-- The points other than the two ends of the chosen pair. -/
abbrev Rest (C S : Type) (i : C) : Type := ({c : C // c ≠ i} × Bool) ⊕ S

omit [Fintype C] [Fintype S] in
/-- Move the two ends of the chosen pair to the front. -/
def slot (S : Type) (i : C) : Fin 2 ⊕ Rest C S i ≃ (C × Bool) ⊕ S where
  toFun := Sum.elim (fun k => Sum.inl (i, decide (k = 1)))
    (Sum.elim (fun p => Sum.inl (p.1.val, p.2)) Sum.inr)
  invFun := Sum.elim (fun p => if h : p.1 = i then Sum.inl (if p.2 then 1 else 0)
    else Sum.inr (Sum.inl (⟨p.1, h⟩, p.2))) fun s => Sum.inr (Sum.inr s)
  left_inv := by
    rintro (k | ⟨⟨c, hc⟩, b⟩ | s)
    · fin_cases k <;> simp
    · simp [hc]
    · rfl
  right_inv := by
    rintro (⟨c, b⟩ | s)
    · by_cases h : c = i
      · subst h
        cases b <;> simp
      · simp [h]
    · rfl

/-- The linear part of the exterior chart about the chosen center. -/
def frame (S : Type) (q : ℝ) (i : C) : (C ⊕ S → Point 2) →L[ℝ] (Rest C S i → Point 2) :=
  let P := fun k : C ⊕ S => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ⊕ S => Point 2) k
  ContinuousLinearMap.pi fun k : Rest C S i =>
    q • (P (Sum.elim (fun p => Sum.inl p.1.val) Sum.inr k) - P (Sum.inl i))

/-- The displacement of the exterior ends. -/
def offset (S : Type) (q : ℝ) (v : C → Point 2) (w : C → ℝ) (i : C) : Rest C S i → Point 2 :=
  Sum.elim (fun p => (q * (sign p.2 * w p.1.val)) • v p.1.val) fun _ => 0

omit [Fintype C] [Fintype S] in
theorem frame_apply (q : ℝ) (v : C → Point 2) (w : C → ℝ) (i : C) (x : C ⊕ S → Point 2)
    (k : Rest C S i) :
    (frame S q i x + offset S q v w i) k =
      q • (ends v w x (slot S i (Sum.inr k)) - x (Sum.inl i)) := by
  rcases k with ⟨c, b⟩ | s
  · change q • (x (Sum.inl c.val) - x (Sum.inl i)) + (q * (sign b * w c.val)) • v c.val =
      q • (x (Sum.inl c.val) + (sign b * w c.val) • v c.val - x (Sum.inl i))
    module
  · change q • (x (Sum.inr s) - x (Sum.inl i)) + 0 = q • (x (Sum.inr s) - x (Sum.inl i))
    rw [add_zero]

/-- Colors of the exterior points. -/
def restLabels (i : C) (s : {c : C // c ≠ i} → Bool) (l : S → Fin 2) : Rest C S i → Fin 2 :=
  Sum.elim (fun p => color (s p.1) p.2) l

/-- The exterior vector of all inactive pairs and spins. -/
def exteriorVector (K : Kernel 2) (Δ B q : ℝ) (v : C → Point 2) (w : C → ℝ) (l : S → Fin 2)
    (i : C) (x : C ⊕ S → Point 2) : Space (magneticExtension K) Δ :=
  ∑ s : {c : C // c ≠ i} → Bool,
    (q ^ (((2:ℕ) + Fintype.card (Rest C S i) : ℝ) * Δ) * q ^ (-(2 * Δ - 2)) *
      ∏ c, (strength Δ B (w c.val) * sign (s c))) •
        outer K Δ (restLabels i s l) (frame S q i x + offset S q v w i)

theorem strength_mul (Δ B : ℝ) (hq : 0 < q) (ht : 0 < t) :
    q ^ (-(2 * Δ - 2)) * strength Δ B (q * t) = strength Δ B t := by
  rw [strength, strength, mul_left_comm (2:ℝ) q t, Real.mul_rpow hq.le (by positivity),
    mul_div_assoc, ← mul_assoc, ← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero, one_mul]

omit [Fintype C] [Fintype S] [DecidableEq C] in
theorem pair_good {v : Point 2} (hv : radius v = 1) (ht : 0 < t) (ht' : t < 1) :
    Good ![-(t • v), t • v] := by
  have hr : radius (t • v) = t := by rw [radius_smul ht.le, hv, mul_one]
  have hne : t • v ≠ 0 := by
    intro h
    rw [h] at hr
    simp [radius] at hr
    exact ht.ne hr
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [neg_eq_self, self_eq_neg]
  · fin_cases k
    · exact neg_ne_zero.mpr hne
    · exact hne
  · fin_cases k
    · change radius (-(t • v)) < 1
      rwa [radius_neg, hr]
    · change radius (t • v) < 1
      rwa [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
