module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Rate

/-! The complex velocities of the two projections, the two central coordinates and the leaf reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

theorem deriv_first (z w : ℂ) (θ : ℝ) :
    HasDerivAt (fun φ => (cos φ : ℂ) * z - (sin φ : ℂ) * w)
      (-((sin θ : ℂ) * z + (cos θ : ℂ) * w)) θ := by
  refine (((hasDerivAt_cos θ).ofReal_comp.mul_const z).sub
    ((hasDerivAt_sin θ).ofReal_comp.mul_const w)).congr_deriv ?_
  rw [Complex.ofReal_neg]
  ring

theorem deriv_second (z w : ℂ) (θ : ℝ) :
    HasDerivAt (fun φ => (sin φ : ℂ) * z + (cos φ : ℂ) * w)
      ((cos θ : ℂ) * z - (sin θ : ℂ) * w) θ := by
  refine (((hasDerivAt_sin θ).ofReal_comp.mul_const z).add
    ((hasDerivAt_cos θ).ofReal_comp.mul_const w)).congr_deriv ?_
  rw [Complex.ofReal_neg]
  ring

theorem deriv_A_true (q : Base N V E) (θ : ℝ) (i : V) :
    HasDerivAt (fun φ => G.A (turn G φ q).1 i true) (-G.A (turn G θ q).1 i false) θ := by
  simp_rw [A_true, A_false]
  exact deriv_first _ _ _

theorem deriv_A_false (q : Base N V E) (θ : ℝ) (i : V) :
    HasDerivAt (fun φ => G.A (turn G φ q).1 i false) (G.A (turn G θ q).1 i true) θ := by
  simp_rw [A_true, A_false]
  exact deriv_second _ _ _

theorem deriv_C_true (q : Base N V E) (θ : ℝ) (e : E) :
    HasDerivAt (fun φ => (turn G φ q).2 (e,true)) (-(turn G θ q).2 (e,false)) θ :=
  deriv_first (q.2 (e,true)) (q.2 (e,false)) θ

theorem deriv_C_false (q : Base N V E) (θ : ℝ) (e : E) :
    HasDerivAt (fun φ => (turn G φ q).2 (e,false)) ((turn G θ q).2 (e,true)) θ :=
  deriv_second (q.2 (e,true)) (q.2 (e,false)) θ

theorem deriv_conj {f : ℝ → ℂ} {v : ℂ} {θ : ℝ} (hf : HasDerivAt f v θ) :
    HasDerivAt (fun φ => conj (f φ)) (conj v) θ :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hf

theorem deriv_drift (q : Base N V E) (θ : ℝ) (i : Side E) :
    HasDerivAt (fun φ => G.drift (turn G φ q) (i,true)) (-mixed G (turn G θ q) i) θ := by
  refine ((deriv_A_true G q θ (corner G.u G.v i)).mul
    (deriv_conj (deriv_C_true G q θ i.1))).congr_deriv ?_
  simp only [mixed, map_neg, mul_neg, neg_mul, neg_add]

theorem deriv_Z (s : ℝ) (x : Snapshot N V E) (θ : ℝ) (i : Side E) :
    HasDerivAt (fun φ => G.Z (turn G φ x.1) s x.2 (i,true))
      (-((s : ℂ) * mixed G (turn G θ x.1) i)) θ := by
  refine ((((deriv_drift G x.1 θ i).const_mul (s : ℂ)).const_add 1).add_const
    (Stream.point x.2 (i,true))).congr_deriv ?_
  rw [mul_neg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
