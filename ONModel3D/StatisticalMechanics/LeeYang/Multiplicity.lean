module

public import ONModel3D.StatisticalMechanics.LeeYang.Minimum
public import ONModel3D.StatisticalMechanics.LeeYang.Moving

/-! The order of vanishing in a hyperbolic direction is minimal among
all line restrictions, continuity/cone-heat.md, lines 45–47 and 124. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial
open MvPolynomial (affineLineRestriction)

variable {ι : Type*} {P : MvPolynomial ι ℝ} {d k : ℕ} {e x v : ι → ℝ}

theorem line_ne_zero (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e) (x : ι → ℝ) :
    affineLineRestriction x e P ≠ 0 := by
  intro h
  exact he.1 ((hP.coeff_affineLineRestriction x e).symm.trans (by rw [h, coeff_zero]))

theorem le_multiplicity_iff (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (x : ι → ℝ) (k : ℕ) :
    k ≤ (affineLineRestriction x e P).rootMultiplicity 0 ↔ X^k ∣ affineLineRestriction x e P := by
  rw [le_rootMultiplicity_iff (line_ne_zero hP he x), map_zero, sub_zero]

theorem dvd_line_of_hyperbolic (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hx : X^k ∣ affineLineRestriction x e P) (v : ι → ℝ) :
    X^k ∣ affineLineRestriction x v P := by
  have h0 : X^k ∣ specialize (moving P x v e) 0 := by
    rw [specialize_moving, zero_smul, add_zero]
    exact dvd_mul_of_dvd_right hx _
  have hs (t : ℝ) : (specialize (moving P x v e) t).Splits := by
    rw [specialize_moving]
    exact (he.2 _).C_mul _
  have h := dvd_constant_of_dvd (monic_moving hP he.1 x v) h0 hs
  rw [constant_moving, (isUnit_C.mpr (inv_ne_zero he.1).isUnit).dvd_mul_left] at h
  exact h

theorem dvd_line_iff (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hv : P.HyperbolicAt v) (x : ι → ℝ) (k : ℕ) :
    X^k ∣ affineLineRestriction x e P ↔ X^k ∣ affineLineRestriction x v P :=
  ⟨fun hx => dvd_line_of_hyperbolic hP he hx v, fun hx => dvd_line_of_hyperbolic hP hv hx e⟩

theorem multiplicity_eq (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hv : P.HyperbolicAt v) (x : ι → ℝ) :
    (affineLineRestriction x e P).rootMultiplicity 0 =
      (affineLineRestriction x v P).rootMultiplicity 0 := by
  refine eq_of_forall_le_iff fun k => ?_
  rw [le_multiplicity_iff hP he, le_multiplicity_iff hP hv, dvd_line_iff hP he hv]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
