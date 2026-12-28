module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Limit
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Scalar probes are polynomials of the finite word probabilities.
Their coefficients may depend on the requested order. In detector
coordinates the probes exhaust the stationary quotient already on
the support of the detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar

open Reference Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing read_box Jet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read residue read_tail read_surjective)

variable {A ι X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Basis ι ℝ X) (D : Detector A X)
    (p : Pattern A → MvPowerSeries ι ℝ) (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

abbrev Probe (A : Type) := MvPolynomial (Pattern A) ℝ

def evaluate : Probe A →ₐ[ℝ] QuotientRing ι F M :=
  MvPolynomial.aeval (read F M ∘ p)

variable [MeasurableSpace A] in
omit [Fintype A] in
theorem evaluate_base (hz : ∀ i, constantCoeff (F i) = 0)
    (q : Letters A) (hp : ∀ x, constantCoeff (p x) = frequency q x) (g : Probe A) :
    residue F M hz (evaluate p F M g) = MvPolynomial.aeval (frequency q) g := by
  have he : (residue F M hz).comp (evaluate p F M) = MvPolynomial.aeval (frequency q) := by
    apply MvPolynomial.algHom_ext
    intro x
    rw [AlgHom.comp_apply,evaluate,MvPolynomial.aeval_X,Function.comp_apply,
      MvPolynomial.aeval_X]
    exact hp x
  exact DFunLike.congr_fun he g

def coordinate (t : ι → ℝ) (i : ι) : Probe A :=
  (∑ y : ↥D.sites → A, MvPolynomial.X ⟨D.sites,y⟩ *
    MvPolynomial.C (b.repr (D.test y) i)) - MvPolynomial.C (t i)

theorem read_coordinate (t : ι → ℝ)
    (hx : ∀ i, column b D _ p i = C (t i) + MvPowerSeries.X i) (i : ι) :
    evaluate p F M (coordinate b D t i) = read F M (MvPowerSeries.X i) := by
  have he : (∑ y : ↥D.sites → A, read F M (p ⟨D.sites,y⟩) *
      algebraMap ℝ (QuotientRing ι F M) (b.repr (D.test y) i)) =
      read F M (C (t i) + MvPowerSeries.X i) := by
    rw [← hx,column_apply]
    simp only [map_sum,map_mul,AlgHom.commutes]
  rw [map_add, c_eq_algebraMap,AlgHom.commutes] at he
  simp only [evaluate,coordinate,map_sub,map_sum,map_mul,MvPolynomial.aeval_X,
    MvPolynomial.aeval_C,Function.comp_apply,he,add_sub_cancel_left]

theorem onto [Fintype ι] (t : ι → ℝ)
    (hx : ∀ i, column b D _ p i = C (t i) + MvPowerSeries.X i) :
    Function.Surjective (evaluate p F M) := by
  intro y
  obtain ⟨g,rfl⟩ := read_surjective F M y
  refine ⟨∑ d ∈ Jet.box ι M, MvPolynomial.C (coeff d g) *
    ∏ i, coordinate b D t i ^ d i,?_⟩
  conv_rhs => rw [read_box (read F M) (read_tail F M)]
  have hc (r : ℝ) : evaluate p F M (MvPolynomial.C r) =
      algebraMap ℝ (QuotientRing ι F M) r := MvPolynomial.aeval_C _ _
  simp only [map_sum,map_mul,map_prod,map_pow,hc,read_coordinate b D p F M t hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar
end
