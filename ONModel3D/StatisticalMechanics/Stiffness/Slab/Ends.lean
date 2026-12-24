module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Moment
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A layered graph between two fixed ends in a homogeneous field, with every leg
turned by its distance from the first end. Only the two ends pay a boundary
term in the curvature, and the partition function at a small imaginary angle
is bounded by the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {ℓ : I → ℕ} {n : ℕ} {β A h : ℝ}


/-- Legs to the first end, to the field and to the last end. -/
def endStrength (ℓ : I → ℕ) (n : ℕ) (β h : ℝ) (k : Fin 3 × I) : ℝ :=
  if k.1 = 0 then edgeField ℓ β k.2 else if k.1 = 1 then h else
    edgeField (fun x => n + 1 - ℓ x) β k.2

/-- The distance of a leg from the first end. -/
def endAngle (ℓ : I → ℕ) (n : ℕ) (k : Fin 3 × I) : ℝ :=
  if k.1 = 0 then 0 else if k.1 = 1 then ℓ k.2 else n + 1

/-- The field of all legs at a site. -/
def endField (ℓ : I → ℕ) (n : ℕ) (β h : ℝ) (x : I) : ℝ :=
  edgeField ℓ β x + (h + edgeField (fun x => n + 1 - ℓ x) β x)

theorem sum_ends (F : Fin 3 × I → ℝ) :
    ∑ k, F k = ∑ x, (F (0,x) + (F (1,x) + F (2,x))) := by
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun x _ => by rw [Fin.sum_univ_three, add_assoc]

theorem legTotal_ends [DecidableEq I] :
    legTotal Prod.snd (endStrength ℓ n β h) = endField ℓ n β h := by
  funext x
  rw [legTotal, Finset.sum_filter, sum_ends]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [endStrength, endField]

omit [Fintype I] in
theorem endStrength_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h) (k : Fin 3 × I) :
    0 ≤ endStrength ℓ n β h k := by
  unfold endStrength
  split_ifs
  exacts [edgeField_nonneg hβ _, hh, edgeField_nonneg hβ _]

/-- One end contributes at most the second moment of the distance. -/
theorem end_moment (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hL : Layered u v J ℓ n β A)
    (hh : 0 < h) (hh1 : h ≤ 1) :
    ∑ m, ∑ x, edgeField ℓ β m * (h * (ℓ x : ℝ)^2 +
      edgeField (fun x => n + 1 - ℓ x) β x * ((n:ℝ) + 1)^2) *
        kernel i j u v J (endField ℓ n β h) m x ≤ momentBound β * A / h := by
  have hs := edgeField_nonneg (ℓ := fun x => n + 1 - ℓ x) hL.strength
  refine le_trans ?_ (second_moment (q := fun x => h + edgeField (fun x => n + 1 - ℓ x) β x)
    h2 h4 hij hL hh hh1 fun x => le_add_of_nonneg_right (hs x))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [response, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [kernel_comm (h := fun z => edgeField ℓ β z + (h + edgeField (fun x => n + 1 - ℓ x) β z)) x m]
  have hK : 0 ≤ edgeField ℓ β m * kernel i j u v J (endField ℓ n β h) m x :=
    mul_nonneg (edgeField_nonneg hL.strength m) (kernel_nonneg hij hL.coupling _ _)
  have h1 : h * (ℓ x : ℝ)^2 + edgeField (fun x => n + 1 - ℓ x) β x * ((n:ℝ) + 1)^2 ≤
      ((ℓ x : ℝ) + 1)^2 * (h + edgeField (fun x => n + 1 - ℓ x) β x) := by
    have h3 : h * (ℓ x : ℝ)^2 ≤ h * ((ℓ x : ℝ) + 1)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 2) hh.le
    have h5 : edgeField (fun x => n + 1 - ℓ x) β x * ((n:ℝ) + 1)^2 =
        edgeField (fun x => n + 1 - ℓ x) β x * ((ℓ x : ℝ) + 1)^2 := by
      by_cases hx : n + 1 - ℓ x = 1
      · have h6 : ℓ x = n := by
          have := hL.range x
          omega
        rw [h6]
      · simp [edgeField, hx]
    rw [h5]
    linarith only [h3]
  calc
    _ = (h * (ℓ x : ℝ)^2 + edgeField (fun x => n + 1 - ℓ x) β x * ((n:ℝ) + 1)^2) *
        (edgeField ℓ β m * kernel i j u v J (endField ℓ n β h) m x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hK
    _ = _ := by
      change _ = _ * (_ * (_ * kernel i j u v J (endField ℓ n β h) m x))
      ring

/-- The curvature is that of the homogeneous field up to the two ends. -/
theorem end_curvature [DecidableEq I] (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j)
    (hL : Layered u v J ℓ n β A) (hh : 0 < h) (hh1 : h ≤ 1) :
    legCurvature (N := N) i j u v J Prod.snd (endStrength ℓ n β h) (endAngle ℓ n)
        (endField ℓ n β h) ≤
      h^2 / 2 * ∑ x, ∑ y, ((ℓ x : ℝ) - ℓ y)^2 * kernel i j u v J (endField ℓ n β h) x y +
        2 * (momentBound β * A / h) := by
  let e₁ := edgeField ℓ β
  let e₂ := edgeField (fun x => n + 1 - ℓ x) β
  let Q := kernel (N := N) i j u v J (endField ℓ n β h)
  have hrev : endField (fun x => n + 1 - ℓ x) n β h = endField ℓ n β h := by
    funext x
    have h5 : edgeField (fun x => n + 1 - (n + 1 - ℓ x)) β x = edgeField ℓ β x := by
      have := hL.range x
      simp only [edgeField, show n + 1 - (n + 1 - ℓ x) = ℓ x by omega]
    simp only [endField, h5]
    ring
  have hE := legCurvature_eq (N := N) (u := u) (v := v) (J := J) (κ := Prod.snd)
    (g := endStrength ℓ n β h) (d := endAngle ℓ n) hij
  rw [legTotal_ends] at hE
  have hm1 := end_moment (N := N) (u := u) (v := v) h2 h4 hij hL hh hh1
  have hm2 := end_moment (N := N) (u := u) (v := v) h2 h4 hij hL.reverse hh hh1
  rw [hrev] at hm2
  have h5 : ∑ k, ∑ l, endStrength ℓ n β h k * endStrength ℓ n β h l *
      (endAngle ℓ n k - endAngle ℓ n l)^2 * Q k.2 l.2 =
        h^2 * ∑ x, ∑ y, ((ℓ x : ℝ) - ℓ y)^2 * Q x y +
          2 * (∑ m, ∑ x, e₁ m * (h * (ℓ x : ℝ)^2 + e₂ x * ((n:ℝ) + 1)^2) * Q m x) +
            2 * (∑ m, ∑ x, e₂ m * (h * (((n:ℝ) + 1) - ℓ x)^2) * Q m x) := by
    simp only [sum_ends]
    have hq (F : I → I → ℝ) : ∑ x, ∑ y, F x y * Q x y = ∑ x, ∑ y, F y x * Q x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [show Q y x = Q x y from kernel_comm _ _]
    have h6 (x y : I) : endStrength ℓ n β h (0,x) * endStrength ℓ n β h (0,y) *
          (endAngle ℓ n (0,x) - endAngle ℓ n (0,y))^2 * Q x y = 0 := by simp [endAngle]
    have h7 : ∑ x, ∑ y, (h * e₁ y * (ℓ x:ℝ)^2) * Q x y = ∑ x, ∑ y, (h * e₁ x * (ℓ y:ℝ)^2) * Q x y :=
      hq fun x y => h * e₁ y * (ℓ x:ℝ)^2
    have h8 : ∑ x, ∑ y, (e₂ x * e₁ y * ((n:ℝ)+1)^2) * Q x y =
        ∑ x, ∑ y, (e₂ y * e₁ x * ((n:ℝ)+1)^2) * Q x y := hq fun x y => e₂ x * e₁ y * ((n:ℝ)+1)^2
    have h9 : ∑ x, ∑ y, (h * e₂ y * (((n:ℝ)+1) - ℓ x)^2) * Q x y =
        ∑ x, ∑ y, (h * e₂ x * (((n:ℝ)+1) - ℓ y)^2) * Q x y :=
      hq fun x y => h * e₂ y * (((n:ℝ)+1) - ℓ x)^2
    have h10 : ∑ x, (∑ y, (endStrength ℓ n β h (0,x) * endStrength ℓ n β h (0,y) *
          (endAngle ℓ n (0,x) - endAngle ℓ n (0,y))^2 * Q x y +
        (endStrength ℓ n β h (0,x) * endStrength ℓ n β h (1,y) *
          (endAngle ℓ n (0,x) - endAngle ℓ n (1,y))^2 * Q x y +
        endStrength ℓ n β h (0,x) * endStrength ℓ n β h (2,y) *
          (endAngle ℓ n (0,x) - endAngle ℓ n (2,y))^2 * Q x y)) +
      (∑ y, (endStrength ℓ n β h (1,x) * endStrength ℓ n β h (0,y) *
          (endAngle ℓ n (1,x) - endAngle ℓ n (0,y))^2 * Q x y +
        (endStrength ℓ n β h (1,x) * endStrength ℓ n β h (1,y) *
          (endAngle ℓ n (1,x) - endAngle ℓ n (1,y))^2 * Q x y +
        endStrength ℓ n β h (1,x) * endStrength ℓ n β h (2,y) *
          (endAngle ℓ n (1,x) - endAngle ℓ n (2,y))^2 * Q x y)) +
      ∑ y, (endStrength ℓ n β h (2,x) * endStrength ℓ n β h (0,y) *
          (endAngle ℓ n (2,x) - endAngle ℓ n (0,y))^2 * Q x y +
        (endStrength ℓ n β h (2,x) * endStrength ℓ n β h (1,y) *
          (endAngle ℓ n (2,x) - endAngle ℓ n (1,y))^2 * Q x y +
        endStrength ℓ n β h (2,x) * endStrength ℓ n β h (2,y) *
          (endAngle ℓ n (2,x) - endAngle ℓ n (2,y))^2 * Q x y)))) =
      h^2 * ∑ x, ∑ y, ((ℓ x : ℝ) - ℓ y)^2 * Q x y +
        (∑ x, ∑ y, (h * e₁ x * (ℓ y:ℝ)^2) * Q x y + ∑ x, ∑ y, (h * e₁ y * (ℓ x:ℝ)^2) * Q x y) +
        (∑ x, ∑ y, (e₂ y * e₁ x * ((n:ℝ)+1)^2) * Q x y +
          ∑ x, ∑ y, (e₂ x * e₁ y * ((n:ℝ)+1)^2) * Q x y) +
        (∑ x, ∑ y, (h * e₂ x * (((n:ℝ)+1) - ℓ y)^2) * Q x y +
          ∑ x, ∑ y, (h * e₂ y * (((n:ℝ)+1) - ℓ x)^2) * Q x y) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [endStrength, endAngle, e₁, e₂, ite_true, one_ne_zero, ite_false,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      ring
    refine h10.trans ?_
    rw [h7, h8, h9]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have h6 : ∑ m, ∑ x, e₂ m * (h * (((n:ℝ) + 1) - ℓ x)^2) * Q m x ≤ momentBound β * A / h := by
    refine le_trans (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun x _ => ?_) hm2
    have h7 : (((n + 1 - ℓ x : ℕ) : ℝ)) = ((n:ℝ) + 1) - ℓ x := by
      rw [Nat.cast_sub (by have := hL.range x; omega)]
      push_cast
      ring
    rw [h7]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_)
      (edgeField_nonneg hL.strength m)) (kernel_nonneg hij hL.coupling _ _)
    exact mul_nonneg (edgeField_nonneg hL.strength x) (sq_nonneg _)
  change 2 * _ = ∑ k, ∑ l, endStrength ℓ n β h k * endStrength ℓ n β h l *
      (endAngle ℓ n k - endAngle ℓ n l)^2 * Q k.2 l.2 at hE
  rw [h5] at hE
  change _ ≤ h^2 / 2 * ∑ x, ∑ y, ((ℓ x : ℝ) - ℓ y)^2 * Q x y + _
  change ∑ m, ∑ x, e₁ m * (h * (ℓ x : ℝ)^2 + e₂ x * ((n:ℝ) + 1)^2) * Q m x ≤ _ at hm1
  linarith only [hE, hm1, h6]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
