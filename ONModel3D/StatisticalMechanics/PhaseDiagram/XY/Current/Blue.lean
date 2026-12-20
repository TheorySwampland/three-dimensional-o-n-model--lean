module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceSector

/-! Conditioning the free current on an interface charge inserts a cosine.
Lowering the two arrow multiplicities gives the product of this cosine with
the bond cosine. The Fourier pair bound gives the Ginibre inequality even
before division by the total mass of the sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace XY
namespace Current

section Pair

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

/-- Expectation of the product of the real parts of two characters. -/
def cosineProduct (q : E → Charge I) (A : E → ℝ) (p r : Charge I) : ℝ :=
  angleAverage q A 1 (fun x => re (p x) * re (r x))

theorem fourier_product (q : E → Charge I) (A : E → ℝ) (p r : Charge I) :
    cosineProduct q A p r = (fourier q A (p*r) + fourier q A (p/r)) / 2 := by
  have hi (s : Charge I) : Integrable (fun x => re (s x) * angleWeight q A 1 x) (product I) :=
    ((continuous_re.comp (map_continuous s)).mul
      (continuous_angleWeight q A 1)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (x : I → Circle) :
      re (p x) * re (r x) * angleWeight q A 1 x =
        (re ((p*r) x) * angleWeight q A 1 x + re ((p/r) x) * angleWeight q A 1 x) / 2 := by
    change _ = (re (p x * r x) * _ + re (p x / r x) * _) / 2
    rw [real_mul,real_div]
    ring
  unfold cosineProduct angleAverage
  simp only [he]
  rw [integral_div,integral_add (hi _) (hi _),fourier,fourier,coefficient,coefficient]
  ring

theorem cosineProduct_inv (q : E → Charge I) (A : E → ℝ) (p r : Charge I) :
    cosineProduct q A p⁻¹ r = cosineProduct q A p r := by
  have he (x : I → Circle) : re (p⁻¹ x) = re (p x) := by
    change re (p x)⁻¹ = _
    rw [re,Circle.coe_inv_eq_conj,Complex.conj_re]
    rfl
  simp only [cosineProduct,he]

theorem fourier_product_lower (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (p r : Charge I) :
    fourier q A r * fourier q A p ≤ cosineProduct q A p r := by
  rw [fourier_product]
  have hp := fourier_pair_le q ha r p
  rw [mul_comm r p] at hp
  apply (sq_le_sq₀ (mul_nonneg (fourier_nonneg q ha r) (fourier_nonneg q ha p))
    (div_nonneg (add_nonneg (fourier_nonneg q ha _) (fourier_nonneg q ha _)) zero_le_two)).mp
  rw [mul_pow]
  exact hp.trans (by nlinarith only [sq_nonneg (fourier q A (p*r) - fourier q A (p/r))])

theorem hasSum_count_product (q : E → Charge I) (A : E → ℝ) (p : Charge I) (e : E) :
    HasSum (fun m => (count m e : ℝ) * mass q A p m)
      (A e * cosineProduct q A p (q e)) := by
  classical
  have h := (hasSum_count q A p (e,true)).add (hasSum_count q A p (e,false))
  change HasSum _
    (A e / 2 * fourier q A (p * q e) + A e / 2 * fourier q A (p * (q e)⁻¹)) at h
  rw [fourier_product,div_eq_mul_inv p (q e),show
    A e * ((fourier q A (p * q e) + fourier q A (p * (q e)⁻¹)) / 2) =
    A e / 2 * fourier q A (p * q e) + A e / 2 * fourier q A (p * (q e)⁻¹) by ring]
  simpa only [count,Nat.cast_add,add_mul] using h

end Pair

variable {Λ : Finset Site} {β : ℝ}

def blueMass (β : ℝ) (d : ↥Λ → ℤ) : ℝ :=
  fourier (bondCharge Λ) (interaction .blue β Λ) (integerCharge d)

def blueNumerator (β : ℝ) (d : ↥Λ → ℤ) (e : ↥(incidentBonds Λ)) : ℝ :=
  cosineProduct (bondCharge Λ) (interaction .blue β Λ) (integerCharge d) (bondCharge Λ e)

theorem hasSum_blue_count (β : ℝ) (d : ↥Λ → ℤ) (e : ↥(incidentBonds Λ))
    (hx : e.val.1 ∈ Λ) (hy : target e.val ∈ Λ) :
    HasSum (fun m => (count m e : ℝ) * divergenceMass .blue β Λ d m)
      (β * blueNumerator β d e) := by
  have h := hasSum_count_product (bondCharge Λ) (interaction .blue β Λ) (integerCharge (-d)) e
  rw [funext (mass_neg_integerCharge .blue β Λ d),interaction_eq .blue β e hx hy,
    integerCharge_neg,cosineProduct_inv] at h
  exact h

theorem blue_count_lower (hβ : 0 ≤ β) (d : ↥Λ → ℤ) (e : ↥(incidentBonds Λ))
    (hx : e.val.1 ∈ Λ) (hy : target e.val ∈ Λ) :
    β * readings (freeLaw β Λ) (bondValue 2 e.val) * blueMass β d ≤
      β * blueNumerator β d e := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hβ
  change readings (spinLaw .blue β Λ) _ * _ ≤ _
  rw [spinLaw_bond .blue β e hx hy]
  exact fourier_product_lower _ (interaction_nonneg .blue hβ Λ) _ _

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
