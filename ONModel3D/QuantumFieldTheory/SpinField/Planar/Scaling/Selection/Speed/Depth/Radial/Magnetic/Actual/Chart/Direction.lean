module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Expand
import Mathlib.Algebra.MvPolynomial.Funext

/-! Recover the multivariate stationary word series from its values
in each detector direction. Only the diagonal of each multilinear
representative occurs in the hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart

open Finset Module Reference Meet Meet.Posterior MvPowerSeries Reference.Substitution
open UniqueCFT.Rigidity.Approx (level mem_level)
open scoped Classical

variable {A ι X : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D : Detector A X} {b : Basis ι ℝ X}

def direction (p : MvPowerSeries ι ℝ) (k : ℕ) (x : ι → ℝ) :=
  ∑ d ∈ level ι k, mon d x * coeff d p

theorem separate {p q : MvPowerSeries ι ℝ} (k : ℕ)
    (h : ∀ x, direction p k x = direction q k x) (d : ι →₀ ℕ) (hd : d.degree = k) :
    coeff d p = coeff d q := by
  let F (a : MvPowerSeries ι ℝ) :=
    ∑ j ∈ level ι k, MvPolynomial.monomial j (coeff j a)
  have he (a : MvPowerSeries ι ℝ) (x : ι → ℝ) :
      MvPolynomial.eval x (F a) = direction a k x := by
    unfold F direction
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),mul_comm,mon]
  have hf : F p = F q :=
    MvPolynomial.funext fun x => (he p x).trans ((h x).trans (he q x).symm)
  have hc := congrArg (fun f : MvPolynomial ι ℝ => f.coeff d) hf
  simpa [F,MvPolynomial.coeff_sum,mem_level.mpr hd] using hc

variable [MeasurableSpace A] {q : Letters A} {k : ℕ} {K : Channel k A}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ}

theorem direction_words (b : Basis ι ℝ X) (q : Letters A) (r : Row B X)
    (t : Letter.Pattern A) (n : ℕ) (x : ι → ℝ) :
    direction (words b q r t) (n+1) x =
      r.terms (n+1) (fun _ => b.equivFunL.symm x) (B.word t.1 t.2) := by
  rw [direction,grouped b r.terms,_root_.sum_apply]
  refine sum_congr rfl fun d hd => ?_
  have hn : d ≠ 0 := by
    intro h
    have he := mem_level.mp hd
    rw [h,map_zero] at he
    omega
  rw [words,map_add,coeff_C_of_ne_zero hn,zero_add,vector_scalar,Reading.Tests.entry,
    _root_.smul_apply,smul_eq_mul]

theorem word_match (b : Basis ι ℝ X) (h₀ : ∀ t, constantCoeff (p t) = Letter.frequency q t)
    (h : ∀ (t : Letter.Pattern A) n x, r.terms (n+1) (fun _ => b.equivFunL.symm x) (B.word t.1 t.2) =
      direction (p t) (n+1) x) :
    words b q r = p := by
  funext t
  ext d
  by_cases he : d = 0
  · rw [he,words,map_add,vector_scalar,vector_zero,r.zero,_root_.zero_apply,map_zero,
      add_zero,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
      constantCoeff_C,h₀]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((Finsupp.degree_eq_zero_iff d).not.mpr he)
  exact separate (n+1) (fun x => (direction_words b q r t n x).trans (h t n x)) d hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart
end
