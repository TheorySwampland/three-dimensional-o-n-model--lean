module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Existence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio

/-! Reduce every hypothesis of the truncation bound to an inequality
about the original horizontal graph. The two sign conventions are
needed separately at a pair of distinct radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E]

structure Dose (g : Graph I E) (w a b : I → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  total : ∑ i, w i * a i * b i ≤ c
  plus : Row g w a c
  minus : Row g w b c

structure Schedule (g : Graph I E) (v w a b : I → ℝ) (L u : ℝ) (S : I → I → Prop) : Prop where
  scale : Scale g (v+w) a b
  outer : Dose g v a b L
  inner : Dose g w a b u
  sep : Separated g (v+w) a b S
  forward : ∀ i j, v i ≠ 0 → w j ≠ 0 → S i j
  backward : ∀ i j, w i ≠ 0 → v j ≠ 0 → S i j

structure External (v w : I → ℝ) (S : I → I → Prop) (d : ℕ) (p n s t : I → ℕ) : Prop where
  pos : Group.total p + Group.total t ≤ d
  neg : Group.total n + Group.total s ≤ d
  plain : ∀ i j, (p i ≠ 0 ∧ n j ≠ 0) ∨ (t i ≠ 0 ∧ s j ≠ 0) → S i j
  source : ∀ i j, p i ≠ 0 ∨ t i ≠ 0 → v j ≠ 0 ∨ w j ≠ 0 → S i j
  target : ∀ i j, v i ≠ 0 ∨ w i ≠ 0 → n j ≠ 0 ∨ s j ≠ 0 → S i j

variable {g : Graph I E} {v w a b : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w}
    {J : I → I → ℝ} {L u : ℝ} {S : I → I → Prop}

theorem Schedule.bound (h : Schedule g v w a b L u S) (hJ : Screen g v w hv hw J)
    {i j : I} (hs : S i j) : J i j ≤ a i * b j :=
  hJ.toBound.separated (add_nonneg hv hw) h.scale h.sep hs

theorem Schedule.control (h : Schedule g v w a b L u S) (hJ : Screen g v w hv hw J) :
    Control g v w hv hw (h.scale.units J) (3*L) (3*u) :=
  hJ.control h.scale
    (hJ.toBound.rows (add_nonneg hv hw) h.scale hv h.outer.nonneg h.outer.total
      h.outer.plus h.outer.minus)
    (hJ.toBound.rows (add_nonneg hv hw) h.scale hw h.inner.nonneg h.inner.total
      h.inner.plus h.inner.minus)
    (fun i j hi hj => h.bound hJ (h.forward i j hi hj))
    (fun i j hi hj => h.bound hJ (h.backward i j hi hj))

theorem Schedule.fits (h : Schedule g v w a b L u S) (hJ : Screen g v w hv hw J)
    {p n s t : I → ℕ} {d : ℕ} (he : External v w S d p n s t) :
    (h.scale.units J).Fits v w d p n s t where
  pos := he.pos
  neg := he.neg
  plain i j hp := (h.scale.units_one_iff J i j).mpr (h.bound hJ (he.plain i j hp))
  source i j hp hu := (h.scale.units_one_iff J i j).mpr (h.bound hJ (he.source i j hp hu))
  target i j hu hn := (h.scale.units_one_iff J i j).mpr (h.bound hJ (he.target i j hu hn))

theorem Schedule.vacuum (h : Schedule g v w a b L u S) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    mass g (v+w) ≤ Real.exp (4*u*L) * mass g v * mass g w := by
  obtain ⟨J,hJ⟩ := exists_screen g v w hv hw
  refine (mass_add_le g v w hv hw J (fun i j _ _ x y => hJ.both (x,i) (y,j))).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) (mass_pos g v).le) (mass_pos g w).le
  have h₀ : 0 ≤ ∑ i, v i * a i * b i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hv i) (h.scale.ha i).le) (h.scale.hb i).le
  rw [mul_assoc 4]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul h.inner.total h.outer.total h₀ h.inner.nonneg)) (by norm_num)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have hs := h.bound hJ (h.backward i j hi hj)
  have ht := (hJ.symm i j).le.trans (h.bound hJ (h.forward j i hj hi))
  rw [sq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hs ht (hJ.nonneg i j)
    ((hJ.nonneg i j).trans hs)) (mul_nonneg (hw i) (hv j))).trans_eq ?_
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
