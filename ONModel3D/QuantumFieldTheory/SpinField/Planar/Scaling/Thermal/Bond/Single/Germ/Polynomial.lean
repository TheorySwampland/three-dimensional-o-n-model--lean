module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.InteriorWord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sample

/-! The real span of neutral cosines is closed under multiplication.
Consequently it contains every polynomial in a fixed lattice sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open XY (Charge)
open Infrared (Dipole)

variable {X Y : Observable}

theorem InteriorWord.one : InteriorWord 1 := by
  rw [show (1 : Observable) = cosine 1 by ext σ; simp [cosine,XY.re]]
  exact letter (one_mem neutral)

theorem InteriorWord.right {q : Charge Site} (hX : InteriorWord X) (hq : q ∈ neutral) :
    InteriorWord (X * cosine q) := by
  change X ∈ Submodule.span ℝ {F | ∃ θ ∈ neutral, F = cosine θ} at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    rw [cosine_product]
    exact words.smul_mem _ (words.add_mem (letter (neutral.mul_mem hp hq))
      (letter (neutral.div_mem hp hq)))
  | zero => rw [zero_mul]; exact words.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact words.add_mem hx hy
  | smul c y _ hy => rw [smul_mul_assoc]; exact words.smul_mem c hy

theorem InteriorWord.mul (hX : InteriorWord X) (hY : InteriorWord Y) :
    InteriorWord (X * Y) := by
  change Y ∈ Submodule.span ℝ {F | ∃ θ ∈ neutral, F = cosine θ} at hY
  induction hY using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q,hq,rfl⟩ := hy
    exact hX.right hq
  | zero => rw [mul_zero]; exact words.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact words.add_mem hx hy
  | smul c y _ hy => rw [mul_smul_comm]; exact words.smul_mem c hy

theorem InteriorWord.pow (hX : InteriorWord X) (n : ℕ) : InteriorWord (X^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n hn => rw [pow_succ]; exact hn.mul hX

def applyPolynomial (P : Polynomial ℝ) (X : Observable) : Observable :=
  ⟨fun σ => P.eval (X σ),P.continuous.comp X.continuous⟩

theorem InteriorWord.polynomial (hX : InteriorWord X) (P : Polynomial ℝ) :
    InteriorWord (applyPolynomial P X) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show applyPolynomial (p+q) X = applyPolynomial p X + applyPolynomial q X from
      ContinuousMap.ext fun σ => Polynomial.eval_add]
    exact words.add_mem hp hq
  | monomial n c =>
    rw [show applyPolynomial (Polynomial.monomial n c) X = c • (X^n) by
      ext σ
      simp only [applyPolynomial,ContinuousMap.coe_mk,Polynomial.eval_monomial,
        ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul]]
    exact words.smul_mem c (hX.pow n)

theorem sample_word (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    {H : Dipole} (ha : H.Admissible) : InteriorWord (Infrared.sample hS z b H) := by
  rw [sample_spread hS z b ha,spread]
  exact words.sum_mem fun i _ => words.smul_mem _ (link_word _ _)

theorem polynomial_sample (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    {H : Dipole} (ha : H.Admissible) (P : Polynomial ℝ) :
    InteriorWord (applyPolynomial P (Infrared.sample hS z b H)) :=
  (sample_word hS z b ha).polynomial P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
