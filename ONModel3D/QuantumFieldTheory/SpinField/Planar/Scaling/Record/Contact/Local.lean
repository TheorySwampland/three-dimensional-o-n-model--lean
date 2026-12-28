module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Remainder

/-! The graph estimate to be used on a fresh middle. Its endpoints
are on the inner vertex boundary of the preserved region, all its
radii there are one, and no restrictions are made on the word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E J : Type}

@[expose] noncomputable def gate (A : I → Prop) (w : List I) : ℝ≥0∞ :=
  if ∃ x ∈ w, A x then 1 else 0

@[expose] noncomputable def spendAt (x : I) : Reading I :=
  fun r => ENNReal.ofReal (1 - r x)

theorem measurable_spend (x : I) : Measurable (spendAt x) :=
  (measurable_const.sub (measurable_pi_apply x)).ennreal_ofReal

variable [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

@[expose] def Rim (D : I → Prop) (x : I) : Prop :=
  D x ∧ ∃ y, ¬ D y ∧ g.jump x y ≠ 0

variable {D : I → Prop}

theorem rim_of_edge {a : I} (ha : ¬ D a) {p : Prefix D} (h : edge g a p ≠ 0) :
    Rim g D p.val.2 := by
  refine ⟨p.property.1,?_⟩
  unfold edge at h
  cases he : p.val.1.reverse with
  | nil =>
    have hn : p.val.2 ≠ a := fun hh => ha (hh ▸ p.property.1)
    simp [he,bare,hn] at h
  | cons y v =>
    have hy : y ∈ p.val.1 := List.mem_reverse.mp (he.symm ▸ List.mem_cons_self)
    refine ⟨y,p.property.2.1 y hy,fun hn => h ?_⟩
    rw [he,bare]
    split
    · rw [rate,hn,ENNReal.ofReal_zero,zero_mul]
    rfl

variable [Fintype I] [Fintype J]

/-- The one ordinary bridge estimate on a graph weakened outside D.
Mark locations in D are indexed by J. -/
@[expose] def Hitting (D A : I → Prop) (Y : J → I) (γ K : ℝ≥0∞) : Prop :=
  ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → (∀ i, D i → r i = 1) →
    ∀ a b, Rim g D a → Rim g D b →
      γ * tested g r a b (gate A) ≤
        K * ∑ j : J, ENNReal.ofReal (pairResponse g r a b (Y j) / 2)

theorem middle_hit (a b : I) (A : I → Prop) (r : I → ℝ) :
    middleLaw g a b (gate A) 1 r = Z g r * tested g r a b (gate A) := by
  simp only [middleLaw,tested,Marked.read_one]

theorem middle_mark (a b x : I) {r : I → ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hx : r x = 1) :
    middleLaw g a b 1 (spendAt x) r = Z g r * ENNReal.ofReal (pairResponse g r a b x / 2) := by
  have hm := Marked.first g hr hu a b (Y := {x})
    (fun y hy => (Finset.mem_singleton.mp hy).symm ▸ hx) one_pos
  simp only [Marked.unitTime,Marked.stay,Finset.sum_singleton,div_one] at hm
  simp only [middleLaw,Pi.one_apply,one_mul]
  exact congrArg (Z g r * ·) hm

theorem middle_replace {A : I → Prop} {Y : J → I} {γ K : ℝ≥0∞}
    (h : Hitting g D A Y γ K) (hy : ∀ j, D (Y j)) (a b : I)
    (ha : Rim g D a) (hb : Rim g D b)
    (r : I → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (hd : ∀ i, D i → r i = 1) :
    γ * middleLaw g a b (gate A) 1 r ≤
      K * ∑ j : J, middleLaw g a b 1 (spendAt (Y j)) r := by
  have hm (j : J) := middle_mark g a b (Y j) hr hu (hd _ (hy j))
  simp only [middle_hit,hm,← Finset.mul_sum]
  rw [mul_left_comm γ,mul_left_comm K]
  exact mul_le_mul_right (h r hr hu hd a b ha hb) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
