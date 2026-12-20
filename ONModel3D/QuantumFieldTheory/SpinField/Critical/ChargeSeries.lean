module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTerm

/-! Positive coefficients for products of the two circular variables
and the other real spin labels, os/angular.md (2). A weight tests
nonnegatively on every monomial. A series acts on these weights by
multiplication, so that the support of a sum need not be enumerated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexOrder ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {h : i ≠ j} {T : Type} [Fintype T]
  {P Q G : (T → Spin N) → ℂ}

structure Weight (h : i ≠ j) (G : (T → Spin N) → ℂ) : Prop where
  cont : Continuous G
  test : ∀ {X}, Term h X → 0 ≤ ∫ η, X η * G η ∂spinProduct N T

theorem Weight.one (h : i ≠ j) : Weight h (fun _ : T → Spin N => 1) :=
  ⟨continuous_const,fun hX => by simpa only [mul_one] using hX.integral_nonneg⟩

theorem Weight.integral_nonneg (hG : Weight h G) : 0 ≤ ∫ η, G η ∂spinProduct N T := by
  simpa only [one_mul] using hG.test (Term.one h)

structure Series (h : i ≠ j) (P : (T → Spin N) → ℂ) : Prop where
  cont : Continuous P
  act : ∀ {G}, Weight h G → Weight h (fun η => P η * G η)

theorem Term.series (hX : Term h P) : Series h P := by
  refine ⟨hX.cont,fun {G} hG => ⟨hX.cont.mul hG.cont,?_⟩⟩
  intro X hx
  simpa only [mul_assoc] using hG.test (hx.mul hX)

namespace Series

theorem integral_nonneg (hP : Series h P) : 0 ≤ ∫ η, P η ∂spinProduct N T := by
  simpa only [mul_one] using (hP.act (Weight.one h)).integral_nonneg

theorem congr (hP : Series h P) (he : ∀ η, P η = Q η) : Series h Q :=
  (funext he : P = Q) ▸ hP

theorem one (h : i ≠ j) : Series h (fun _ : T → Spin N => 1) :=
  (Term.one h).series

theorem zero (h : i ≠ j) : Series h (fun _ : T → Spin N => 0) := by
  refine ⟨continuous_const,fun hG => ⟨continuous_const.mul hG.cont,?_⟩⟩
  intro X _
  simp

theorem add (hP : Series h P) (hQ : Series h Q) :
    Series h (fun η => P η + Q η) := by
  refine ⟨hP.cont.add hQ.cont,fun {G} hG => ⟨(hP.cont.add hQ.cont).mul hG.cont,?_⟩⟩
  intro X hX
  have hp := hP.act hG
  have hq := hQ.act hG
  simp only [add_mul,mul_add]
  rw [integral_add (f := fun η => X η * (P η * G η)) (g := fun η => X η * (Q η * G η))
    ((hX.cont.mul hp.cont).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hX.cont.mul hq.cont).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact add_nonneg (hp.test hX) (hq.test hX)

theorem mul (hP : Series h P) (hQ : Series h Q) :
    Series h (fun η => P η * Q η) := by
  refine ⟨hP.cont.mul hQ.cont,fun hG => ?_⟩
  simpa only [mul_assoc] using hP.act (hQ.act hG)

theorem scale (hP : Series h P) {c : ℝ} (hc : 0 ≤ c) :
    Series h (fun η => (c:ℂ) * P η) := by
  refine ⟨hP.cont.const_mul _,fun {G} hG => ⟨(hP.cont.const_mul _).mul hG.cont,?_⟩⟩
  intro X hX
  simp only [mul_assoc,mul_left_comm (X _) (c:ℂ),integral_const_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) ((hP.act hG).test hX)

theorem pow (hP : Series h P) (n : ℕ) : Series h (fun η => P η ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one h (T := T))
  | succ n ih => simpa only [pow_succ] using ih.mul hP

theorem sum {I : Type} (s : Finset I) (f : I → (T → Spin N) → ℂ)
    (hf : ∀ x ∈ s, Series h (f x)) :
    Series h (fun η => ∑ x ∈ s, f x η) := by
  exact (Finset.sum_induction f (Series h) (fun _ _ ha hb => ha.add hb) (zero h) hf).congr
    (fun η => Finset.sum_apply η s f)

theorem prod {I : Type} (s : Finset I) (f : I → (T → Spin N) → ℂ)
    (hf : ∀ x ∈ s, Series h (f x)) :
    Series h (fun η => ∏ x ∈ s, f x η) := by
  exact (Finset.prod_induction f (Series h) (fun _ _ ha hb => ha.mul hb) (one h) hf).congr
    (fun η => Finset.prod_apply η s f)

/-- Replace each slot by a series with a nonnegative remainder. -/
theorem prod_sub {I : Type} (s : Finset I) (f g : I → (T → Spin N) → ℂ)
    (hf : ∀ x, Series h (f x)) (hg : ∀ x, Series h (g x))
    (hd : ∀ x, Series h (fun η => g x η - f x η)) :
    Series h (fun η => (∏ x ∈ s, g x η) - ∏ x ∈ s, f x η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,sub_self] using (zero h (T := T))
  | @insert x s hx ih =>
    have hm := ((hd x).mul (prod s g fun y _ => hg y)).add ((hf x).mul ih)
    refine hm.congr fun η => ?_
    rw [Finset.prod_insert hx,Finset.prod_insert hx]
    ring

end Series
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
