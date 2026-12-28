module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage

/-! Positive combinations of Fourier words with one more positive label
than negative labels. Multiplication by an internal cosine preserves this
class. Individual readings may have either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian.Bridge.Arm
open scoped ComplexConjugate

def word (P N : List Site) (σ : SpinConfiguration 2) : ℂ :=
  ((labels P / labels N) (phase σ) : ℂ)

inductive Charged (A : Finset Site) : Reading → Prop where
  | zero : Charged A 0
  | atom (P N : List Site) (hp : ∀ x ∈ P, x ∈ A) (hn : ∀ x ∈ N, x ∈ A)
      (he : P.length = N.length + 1) : Charged A (word P N)
  | add {F G : Reading} : Charged A F → Charged A G → Charged A (F + G)
  | scale {c : ℝ} {F : Reading} : 0 ≤ c → Charged A F → Charged A (fun σ => F σ * (c : ℂ))

variable {A : Finset Site} {F : Reading} {a b : Site}

theorem continuous_word (P N : List Site) : Continuous (word P N) :=
  continuous_subtypeVal.comp ((map_continuous (labels P / labels N)).comp continuous_phase)

theorem Charged.continuous (h : Charged A F) : Continuous F := by
  induction h with
  | zero => exact continuous_const
  | atom P N => exact continuous_word P N
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale _ _ ih => exact ih.mul continuous_const

private theorem labels_local {σ τ : SpinConfiguration 2} (he : Set.EqOn σ τ (↑A : Set Site))
    (P : List Site) (hp : ∀ x ∈ P, x ∈ A) : labels P (phase σ) = labels P (phase τ) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    have hx : phase σ x = phase τ x := congrArg XY.point (he (hp x (by simp)))
    rw [labels_cons, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply,
      ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))]
    exact congrArg (· * _) hx

theorem Charged.locality (h : Charged A F) : Local A F := by
  intro σ τ he
  induction h with
  | zero => rfl
  | atom P N hp hn =>
    change (↑(labels P (phase σ) / labels N (phase σ)) : ℂ) = _
    rw [labels_local he P hp, labels_local he N hn]
    rfl
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂]
  | scale _ _ ih => exact congrArg (· * _) ih

theorem charged_point (ha : a ∈ A) : Charged A (fun σ => (phase σ a : ℂ)) := by
  have he : (fun σ => (phase σ a : ℂ)) = word [a] [] := by
    funext σ
    simp only [word, labels_cons, labels_nil, mul_one, div_one]
    rfl
  rw [he]
  exact .atom _ _ (by simpa) (by simp) rfl

theorem Charged.dipole (h : Charged A F) (ha : a ∈ A) (hb : b ∈ A) :
    Charged A (fun σ => F σ * (↑(phase σ a / phase σ b) : ℂ)) := by
  induction h with
  | zero => simpa using! (Charged.zero (A := A))
  | atom P N hp hn he =>
    have hh : (fun σ => word P N σ * (↑(phase σ a / phase σ b) : ℂ)) =
        word (a::P) (b::N) := by
      funext σ
      rw [word, word, labels_cons, labels_cons, mul_div_mul_comm,
        ContinuousMonoidHom.mul_apply, Circle.coe_mul, mul_comm]
      rfl
    rw [hh]
    exact .atom _ _ (by simpa [ha] using hp) (by simpa [hb] using hn) (by simpa using he)
  | add _ _ h₁ h₂ =>
    simp only [Pi.add_apply, add_mul]
    exact h₁.add h₂
  | scale h₀ _ ih =>
    simp_rw [mul_right_comm _ (↑_ : ℂ) (↑(_ / _ : Circle) : ℂ)]
    exact ih.scale h₀

theorem Charged.cosine (h : Charged A F) (ha : a ∈ A) (hb : b ∈ A) :
    Charged A (fun σ => F σ * (XY.re (phase σ a / phase σ b) : ℂ)) := by
  have he (u v : Circle) : (XY.re (u / v) : ℂ) =
      ((↑(u / v) : ℂ) + (↑(v / u) : ℂ)) * ((1 / 2 : ℝ) : ℂ) := by
    rw [← inv_div u v, Circle.coe_inv_eq_conj, Complex.add_conj, XY.re]
    push_cast
    ring
  simp only [he, ← mul_assoc, mul_add]
  exact ((h.dipole ha hb).add (h.dipole hb ha)).scale (by norm_num)

theorem Charged.score_mul (h : Charged A F) (ha : a ∈ A) :
    Charged A (fun σ => F σ * (score A a (phase σ) : ℂ)) := by
  suffices ∀ S : Finset Site, S ⊆ A → Charged A (fun σ => F σ * (score S a (phase σ) : ℂ)) from
    this A Finset.Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa [score] using! (Charged.zero (A := A))
  | @insert x S hx ih =>
    intro hs
    simp only [score, Finset.sum_insert hx, Complex.ofReal_add, mul_add]
    exact (h.cosine (hs (Finset.mem_insert_self _ _)) ha).add
      (ih ((Finset.subset_insert _ _).trans hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
end
