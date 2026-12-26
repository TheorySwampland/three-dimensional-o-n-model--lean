module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry

/-! Swapping the two coordinates identifies the two mixed entries.
Neutrality makes their sum zero. The remaining diagonal entries are
each half the real part of the complex covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision MeasureTheory

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {f g : RealTest}

private theorem off_diagonal (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g) :
    (∫ ω, ω (componentTest 0 f) * ω (componentTest 1 g) ∂μ.toMeasure) = 0 := by
  let X (i j : Fin 2) (ω : Field 2) := ω (componentTest i f) * ω (componentTest j g)
  have hi (i j : Fin 2) : Integrable (X i j) μ.toMeasure :=
    (regular h).products.pair _ _
  have hs : (∫ ω, X 1 0 ω ∂μ.toMeasure) = ∫ ω, X 0 1 ω ∂μ.toMeasure := by
    simpa only [X, Equiv.swap_apply_left, Equiv.swap_apply_right] using
      Collision.permuted_pair (orthogonal_limit h.free h.raw h.limit.1) (Equiv.swap 0 1) 0 1 f g
  have hz : (∫ ω, magnetic ω f * magnetic ω g ∂μ.toMeasure) = 0 := by
    simpa only [table, moment, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      map_one, mul_one] using
      (regular h).stable.symmetric.neutral [⟨f,hf⟩,⟨g,hg⟩] [] (by simp)
  have hw : Integrable (fun ω => magnetic ω f * magnetic ω g) μ.toMeasure := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, mul_one] using
      integrable_word (regular h).products [f,g] []
  have he (ω : Field 2) : (magnetic ω f * magnetic ω g).im = X 0 1 ω + X 1 0 ω := by
    simp [magnetic, X]
    rfl
  have ht := integral_im hw
  simp only [RCLike.im_to_complex, he, hz, Complex.zero_im] at ht
  rw [integral_add (hi 0 1) (hi 1 0), hs] at ht
  exact add_self_eq_zero.mp ht

theorem unit_pair (h : Input ν S z μ Δ) {c : Spacing} (hc : c.val ^ 2 = 2)
    (i j : Fin 2) (hf : Window f) (hg : Window g) :
    RealWord (Orbit.change c μ) ![i,j] ![f,g] =
      if i = j then (moment μ [f] [g]).re else 0 := by
  have ho := orthogonal_limit h.free h.raw h.limit.1
  rw [RealWord, Orbit.change, mixedMoment_map_smul, hc]
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hij : i = j
  · subst j
    have he := Collision.permuted_pair ho (Equiv.swap 0 i) 0 0 f g
    rw [Equiv.swap_apply_left] at he
    rw [he, ite_eq_left rfl, moment_singleton, magnetic_pair h.free h.raw h.limit,
      Complex.ofReal_re]
    rfl
  rw [ite_eq_right hij]
  have hz := off_diagonal h hf hg
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact mul_eq_zero_of_right _ hz
  have he := Collision.permuted_pair ho (Equiv.swap 0 1) 0 1 f g
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at he
  exact mul_eq_zero_of_right _ (he.trans hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
