module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Short

/-! Costs of long tuples and matching tuples in the smaller table.
Only the retained positions need a common public labelling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] [MeasurableSpace A]
    {P : Measure A} {μ : FieldLaw 2}
    {T : A → Table I} {U : A → Table J} {e : J ↪ I}
    {w : A → Weight I} {v : A → Weight J} {M L C E : ℝ} {n : ℕ}

def Far (P : Measure A) (μ : FieldLaw 2) (T : A → Table I) (M L : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin n → I, (∃ a, Grid.Included (T a).layout M n i ∧
    ¬Grid.Included (T a).layout L n i) → ∀ b, Mean P μ (fun a => (T a).read μ n i b) E

def Near (P : Measure A) (μ : FieldLaw 2) (T : A → Table I) (U : A → Table J)
    (e : J ↪ I) (L : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin n → J, (∃ a, Grid.Included (U a).layout L n i) → ∀ b,
    Mean P μ (fun a ω => (T a).read μ n (e ∘ i) b ω - (U a).read μ n i b ω) E

def count (I : Type) [Fintype I] (n : ℕ) (C E : ℝ) :=
  (Fintype.card (Fin n → I) : ℝ) * (Fintype.card (Fin n → Axis) * (C * E))

theorem masked {X : A → Field 2 → ℝ} {Q : A → Prop} {u : A → ℝ}
    (hc : 0 ≤ C) (he : 0 ≤ E) (hw : ∀ a, Q a → |u a| ≤ C)
    (h : (∃ a, Q a) → Mean P μ X E) :
    Mean P μ (fun a ω => if Q a then u a * X a ω else 0) (C*E) := by
  by_cases hq : ∃ a, Q a
  · refine (h hq).scaled hc (fun a ω => ?_)
    split
    · next ha =>
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw a ha) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg hc (abs_nonneg _)
  · simp only [not_exists.mp hq,ite_false]
    exact Mean.zero (mul_nonneg hc he)

theorem assemble {X : (Fin n → I) → (Fin n → Axis) → A → Field 2 → ℝ}
    {Y : A → Field 2 → ℝ} (hx : ∀ i b, Mean P μ (X i b) (C*E))
    (hy : ∀ a ω, Y a ω = (n.factorial:ℝ)⁻¹ * ∑ i, ∑ b, X i b a ω) :
    Mean P μ Y (count I n C E) := by
  have hf : |(n.factorial:ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  have hh := (Mean.sum fun i => Mean.sum (hx i)).scaled (Y := Y) zero_le_one
    (fun a ω => by rw [hy,abs_mul]; exact mul_le_mul_of_nonneg_right hf (abs_nonneg _))
  rw [one_mul] at hh
  exact hh

theorem Far.layer (hf : Far P μ T M L n E) (he : 0 ≤ E)
    (hl : L ≤ M) (hm : 0 ≤ M) (hc : 0 ≤ C) (hn : n ≤ 3)
    (hw : ∀ a, Response.Root.Bounded (T a).layout M C (w a)) :
    Mean P μ (fun a ω => (T a).layer μ M (w a) n ω - (T a).layer μ L (w a) n ω)
      (count I n (C*M^3) E) := by
  let Q (i : Fin n → I) (a : A) :=
    Grid.Included (T a).layout M n i ∧ ¬Grid.Included (T a).layout L n i
  have hu (i : Fin n → I) (b : Fin n → Axis) := masked (Q := Q i)
    (X := fun a => (T a).read μ n i b) (u := fun a => w a n i b)
    (by positivity : 0 ≤ C*M^3) he (fun a ha => hw a n hn i ha.1 b) (fun ha => hf i ha b)
  refine assemble hu (fun a ω => ?_)
  rw [Table.layer,Table.layer,← mul_sub,← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Grid.Included (T a).layout L n i
  · have hj : Grid.Included (T a).layout M n i :=
      ⟨hi.1,hi.2.1,fun j k => (hi.2.2 j k).trans hl⟩
    simp [Q,hi,hj]
  · by_cases hj : Grid.Included (T a).layout M n i <;> simp [Q,hi,hj]

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
