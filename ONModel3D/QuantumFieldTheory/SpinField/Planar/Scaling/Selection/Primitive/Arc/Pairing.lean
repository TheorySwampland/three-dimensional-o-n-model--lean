module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Replacement
public import UniqueCFT.Analysis.Rigidity.Arc.Analytic
public import UniqueCFT.Analysis.Rigidity.Arc.FormalColumn
public import UniqueCFT.Analysis.Rigidity.Approx.Artin

/-! Pass from a formal force to a different analytic one. The differential
is computed before evaluation in the quotient. The derivatives of the
coefficient matrix disappear only after its factors have been shown to
vanish in every test jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The alternating part of the product of a coefficient matrix
with the differential of a list of generators. -/
def skewDerivative (L : ι → κ → MvPowerSeries ι ℂ) (h : κ → MvPowerSeries ι ℂ)
    (i j : ι) : MvPowerSeries ι ℂ :=
  (∑ k, L i k * pderiv j (h k)) - ∑ k, L j k * pderiv i (h k)

variable {F : ι → MvPowerSeries ι ℂ} {h : κ → MvPowerSeries ι ℂ}
    {g : ι → ι → MvPowerSeries ι ℂ} {V L : ι → κ → MvPowerSeries ι ℂ}

private theorem column_in_jet {n : ℕ} (φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n)
    (hz : ∀ k, φ (h k) = 0) (hF : ∀ l, F l = ∑ k, V l k * h k)
    (hL : ∀ i k, L i k = ∑ l, g i l * V l k) (i j : ι) :
    φ (∑ l, g i l * pderiv j (F l)) = φ (∑ k, L i k * pderiv j (h k)) := by
  simp only [hF,hL,map_sum,Derivation.leibniz,smul_eq_mul,map_add,map_mul,hz,zero_mul,
    add_zero,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem skewDerivative_in_jet {n : ℕ} (φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n)
    (hz : ∀ k, φ (h k) = 0) (hF : ∀ l, F l = ∑ k, V l k * h k)
    (hL : ∀ i k, L i k = ∑ l, g i l * V l k) (i j : ι) :
    φ (skewDerivative g F i j) = φ (skewDerivative L h i j) := by
  rw [skewDerivative,skewDerivative,map_sub,map_sub,
    column_in_jet φ hz hF hL i j,column_in_jet φ hz hF hL j i]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq ι] (b : Basis ι ℝ E) {f : E → E} {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- A formal factorization of the analytic replacement and a linear
congruence on its paired coefficients give the finite jet tests. The
original force is allowed to be a divergent formal series. -/
theorem pairing_test_of_replacement
    (hf : AnalyticAt ℝ f 0) (hint : ∀ k, Dependent F (h k))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range h))
    (hV : ∀ i, scalar (residual b f i) = ∑ k, V i k * h k)
    (hg : ∀ i j, constantCoeff (g i j) = (B (b j) (b i) : ℂ))
    (hL : ∀ i k, L i k = ∑ l, g i l * V l k)
    (hsk : ∀ i j, skewDerivative L h i j ∈ Ideal.span (Set.range h)) :
    PairingTest b f B := by
  intro N
  refine ⟨g,hg,?_⟩
  intro n _ φ hl hz i j
  have hh := jet_zero_of_replacement hint hmod φ hl hz
  have hk : ∀ k, φ (h k) = 0 := fun k => hh _ (Ideal.subset_span (Set.mem_range_self k))
  simp only [scalar_column b hf]
  exact (skewDerivative_in_jet φ hk hV hL i j).trans (hh _ (hsk i j))

/-- The positive pairing for the replacement need retain only the value
of the formal pairing at the origin. -/
theorem relative_of_replacement
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hd : HasFDerivAt f (0 : E →L[ℝ] E) 0)
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u) (hint : ∀ k, Dependent F (h k))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range h))
    (hV : ∀ i, scalar (residual b f i) = ∑ k, V i k * h k)
    (hg : ∀ i j, constantCoeff (g i j) = (B (b j) (b i) : ℂ))
    (hL : ∀ i k, L i k = ∑ l, g i l * V l k)
    (hsk : ∀ i j, skewDerivative L h i j ∈ Ideal.span (Set.range h)) :
    ∃ G, G 0 = B ∧ Relative G f :=
  relative_of_jets b (Approx.preserves ι) hf hz hd hp
    (pairing_test_of_replacement b hf hint hmod hV hg hL hsk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
