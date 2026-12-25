module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Sign

/-! The sign of traceaxis/exchange.md (1) in two orthogonal real colours. The planar
rotations express the tables with two labels of each sign through products of the
real and imaginary parts of the windowed coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph

open StatisticalMechanics.LeeYang (mean)
open LayerBridge.Capacity (exchange continuous_exchange mean_add mean_const_mul)
open Product (table value continuous_value labels continuous_labels mean_labels_zero rotateAll
  mean_rotateAll value_rotate)
open FixedCenter.Large.Charge (plane)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {f g : I → ℝ}

/-- The windowed component `Y f` along the first axis. -/
def first (i j : Fin N) (f : I → ℝ) (σ : I → Spin N) : ℝ := (value i j f σ).re

/-- The windowed component `X f` along the second axis. -/
def second (i j : Fin N) (f : I → ℝ) (σ : I → Spin N) : ℝ := (value i j f σ).im

theorem first_eq (i j : Fin N) (f : I → ℝ) (σ : I → Spin N) :
    first i j f σ = ∑ x, f x * (σ x).val i := by
  simp [first, value, QuantumFieldTheory.SpinField.Critical.Charge.coord]

theorem second_eq (i j : Fin N) (f : I → ℝ) (σ : I → Spin N) :
    second i j f σ = ∑ x, f x * (σ x).val j := by
  simp [second, value, QuantumFieldTheory.SpinField.Critical.Charge.coord]

theorem continuous_first (i j : Fin N) (f : I → ℝ) : Continuous (first i j f) :=
  Complex.continuous_re.comp (continuous_value i j f)

theorem continuous_second (i j : Fin N) (f : I → ℝ) : Continuous (second i j f) :=
  Complex.continuous_im.comp (continuous_value i j f)

/-- The quarter turn of the plane. -/
theorem exists_turn (hij : i ≠ j) : ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
    ∀ (f : I → ℝ) (σ : I → Spin N), first i j f (rotateAll U σ) = -second i j f σ ∧
      second i j f (rotateAll U σ) = first i j f σ := by
  refine ⟨((plane hij).single i).turn.rotation (Real.pi / 2), fun f σ => ?_⟩
  have h := value_rotate hij (Real.pi / 2) f σ
  have he : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [he] at h
  simp only [first, second, h, Complex.I_mul_re, Complex.I_mul_im, and_self]

/-- The two-point function is twice that of one component. -/
theorem two_eq (hij : i ≠ j) (f x : I → ℝ) :
    two u v J i j f x = 2 * mean (exchange u v J) fun σ => first i j f σ * first i j x σ := by
  have hz := mean_labels_zero (u := u) (v := v) (J := J) (P := {f, x}) (M := 0) hij (by simp) 1
  have hc (P M) : Continuous fun σ : I → Spin N => (1 * labels i j P M σ).re :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_labels i j P M))
  have hl : Continuous fun σ : I → Spin N => (labels i j {f} {x} σ).re :=
    Complex.continuous_re.comp (continuous_labels i j {f} {x})
  rw [← mean_const_mul, two, table, ← add_zero (mean _ _), ← hz,
    ← mean_add _ hl (hc _ _)
      (continuous_exchange (u := u) (v := v) (J := J) N)]
  refine congrArg _ (funext fun σ => ?_)
  simp only [labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_zero, Multiset.prod_zero, mul_one,
    one_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im, first]
  ring

/-- The table with two equal labels in terms of one orthogonal pairing. -/
theorem table_eq (hij : i ≠ j) (x f g : I → ℝ) :
    table u v J i j {x, x} {f, g} = 8 * mean (exchange u v J) fun σ =>
      first i j f σ * first i j x σ * (second i j g σ * second i j x σ) := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hz := mean_labels_zero (u := u) (v := v) (J := J) (P := {x, x, f, g}) (M := 0) hij
    (by simp) (-1)
  have hc (c : ℂ) (P M) : Continuous fun σ : I → Spin N => (c * labels i j P M σ).re :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_labels i j P M))
  have hl : Continuous fun σ : I → Spin N => (labels i j {x, x} {f, g} σ).re :=
    Complex.continuous_re.comp (continuous_labels i j {x, x} {f, g})
  let A (f g : I → ℝ) (σ : I → Spin N) : ℝ :=
    first i j f σ * first i j x σ * (second i j g σ * second i j x σ)
  have hA (f g : I → ℝ) : Continuous (A f g) :=
    ((continuous_first i j f).mul (continuous_first i j x)).mul
      ((continuous_second i j g).mul (continuous_second i j x))
  have hs : mean (exchange u v J) (A g f) = mean (exchange u v J) (A f g) := by
    obtain ⟨U, hU⟩ := exists_turn (I := I) hij
    rw [← mean_rotateAll U (hA g f)]
    refine congrArg _ (funext fun σ => ?_)
    simp only [A, (hU _ σ).1, (hU _ σ).2]
    ring
  have h8 : 8 * mean (exchange u v J) (A f g) = mean (exchange u v J) (fun σ => 4 * A f g σ) +
      mean (exchange u v J) fun σ => 4 * A g f σ := by
    rw [mean_const_mul, mean_const_mul, hs]
    ring
  change _ = 8 * mean (exchange u v J) (A f g)
  rw [h8, ← mean_add _ ((hA f g).const_mul 4) ((hA g f).const_mul 4) hH, table,
    ← add_zero (mean _ _), ← hz,
    ← mean_add _ hl (hc _ _ _) hH]
  refine congrArg _ (funext fun σ => ?_)
  simp only [A, labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_zero, Multiset.prod_zero, mul_one,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, first, second,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  ring

/-- The orthogonal pairing against the product of two pairings in one colour,
traceaxis/exchange.md (1), for a window `x` of arbitrary signs. -/
theorem cross_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : I → ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    mean (exchange u v J) (fun σ =>
        first i j f σ * first i j x σ * (second i j g σ * second i j x σ)) ≤
      mean (exchange u v J) (fun σ => first i j f σ * first i j x σ) *
        mean (exchange u v J) (fun σ => first i j g σ * first i j x σ) := by
  have h := deficit_nonneg (u := u) (v := v) hij hJ x hf hg
  have hm (f : I → ℝ) : two u v J i j x f = 2 * mean (exchange u v J) fun σ =>
      first i j f σ * first i j x σ := by
    rw [two_eq hij]
    refine congrArg (2 * ·) (congrArg _ (funext fun σ => mul_comm _ _))
  rw [deficit, hm, hm, table_eq hij] at h
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph
end
