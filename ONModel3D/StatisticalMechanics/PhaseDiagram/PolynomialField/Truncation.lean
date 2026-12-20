module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Reflection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.SpinKernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.TwistBound

/-! Finite layers for embedding/polynomial.md, lines 53–85.
The entire feature space is truncated at M+d. The linear response
sees M layers. Their ratio tends to one at each pair of spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace PolynomialField

open QuantumFieldTheory.SpinField.Critical.Tail

variable {N : ℕ+} {d k : ℕ} {β δ : ℝ}

def monomial (p : Fin d → Fin N) (x : Spin N) : ℝ := ∏ i, spinCoordinate N (p i) x

theorem continuous_monomial (p : Fin d → Fin N) : Continuous (monomial p) :=
  continuous_finsetProd _ fun i _ => (spinCoordinate N (p i)).continuous

def shiftedKernel (β δ : ℝ) (p : Fin d → Fin N) (M : ℕ) (u : ℝ) (x y : Spin N) : ℝ :=
  (monomialGenerator β p M).twist δ u (vector β (spinCoordinate N) (M+d) x)
    (vector β (spinCoordinate N) (M+d) y)

theorem shiftedKernel_pair (hδ : δ ∈ Set.Icc 0 1) (β : ℝ) (p : Fin d → Fin N) (M : ℕ)
    (a b : ℝ × Spin N) :
    pairing ((monomialGenerator β p M).pair δ (vector β (spinCoordinate N) (M+d))
      (continuous_vector _ _ _)) a b = shiftedKernel β δ p M (a.1-b.1) a.2 b.2 :=
  (monomialGenerator β p M).pair_sum hδ _ (continuous_vector _ _ _) a b

theorem shiftedKernel_zero (hβ : 0 < β) (δ : ℝ) (p : Fin d → Fin N) (M : ℕ) (x y : Spin N) :
    shiftedKernel β δ p M 0 x y = Layer.partialKernel β (spinCoordinate N) (M+d) x y := by
  rw [shiftedKernel,Generator.twist_zero,inner_vector hβ]

theorem shiftedKernel_le (hβ : 0 < β) (hδ : δ ∈ Set.Icc 0 1)
    (p : Fin d → Fin N) (M : ℕ) (u : ℝ) (x y : Spin N) :
    shiftedKernel β δ p M u x y ≤ Real.exp β := by
  let A := monomialGenerator β p M
  have hl := (abs_le.mp (abs_partialKernel_le hβ (M+d) x y)).2
  let V := vector β (spinCoordinate N) (M+d)
  have hr : ⟪A.rotation (u/δ) (V x),V y⟫_ℝ ≤ Real.exp β := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [(A.rotation (u/δ)).norm_map]
    exact (mul_le_mul (norm_vector_le hβ (M+d) x) (norm_vector_le hβ (M+d) y)
      (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Real.exp_pos β).le)
  rw [shiftedKernel,Generator.twist,inner_vector hβ]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hδ.2))
    (mul_le_mul_of_nonneg_left hr hδ.1)).trans_eq (by ring)

def approx (β C : ℝ) (p : Fin d → Fin N) (M : ℕ) (u : ℝ) (x y : Spin N) : ℝ :=
  Layer.partialKernel β (spinCoordinate N) (M+d) x y * Real.exp
    (u * (((monomial p x - monomial p y) * Layer.partialKernel β (spinCoordinate N) M x y) /
      Layer.partialKernel β (spinCoordinate N) (M+d) x y) - C * u^2 / 2)

theorem exists_twist_parameters (hβ : 0 < β) (p : Fin d → Fin N) :
    ∃ δ C : ℝ, δ ∈ Set.Icc 0 1 ∧ 0 ≤ C ∧ ∀ᶠ M in atTop, ∀ u x y,
      0 ≤ approx β C p M u x y ∧ approx β C p M u x y ≤ shiftedKernel β δ p M u x y := by
  let L := Real.exp (-β)/2
  let D := Real.sqrt (Real.exp β)
  let A := D + Real.sqrt
    (∑' n : ℕ, (Layer.coefficient β n ^ 2 / Layer.coefficient β (n+d))^2)
  have hL : 0 < L := half_pos (Real.exp_pos _)
  let δ := (L/2) / (L+D^2)
  let b := L/2
  have hb : 0 < b := half_pos hL
  have hd : 0 < L+D^2 := by positivity
  have hδ : 0 < δ := div_pos hb hd
  have hδ1 : δ ≤ 1 := (div_le_one hd).mpr (by linarith [sq_nonneg D])
  have hbL : b ≤ (1-δ)*L - δ*D^2 := by
    have he : δ * (L+D^2) = L/2 := div_mul_cancel₀ _ hd.ne'
    unfold b
    linarith only [he]
  refine ⟨δ,δ⁻¹ * A^2 / b + (A*D/b)^2,⟨hδ.le,hδ1⟩,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat d).eventually (eventually_partialKernel_ge N hβ)]
    with M hM u x y
  have hp : L ≤ Layer.partialKernel β (spinCoordinate N) (M+d) x y := hM x y
  refine ⟨mul_nonneg (hL.le.trans hp) (Real.exp_pos _).le,?_⟩
  rw [← inner_vector hβ] at hp
  have he := (monomialGenerator β p M).exp_le_twist hδ hδ1 hb
    (norm_vector_le hβ (M+d) x) (norm_vector_le hβ (M+d) y)
    (monomialGenerator_norm_le hβ (spinCoordinate N) (spin_unit N) p M x)
    (monomialGenerator_norm_le hβ (spinCoordinate N) (spin_unit N) p M y)
    hp hbL u
  rw [monomialGenerator_inner hβ,inner_vector hβ] at he
  exact he

end PolynomialField

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
