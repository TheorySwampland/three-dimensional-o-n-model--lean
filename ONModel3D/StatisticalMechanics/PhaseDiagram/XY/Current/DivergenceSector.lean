module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Divergence

/-! A prescribed divergence gives an unnormalized sector relative to the
sourceless partition function. The one-site and dipole sectors are the two
insertions used for counting oriented segments in a box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open MeasureTheory
open scoped InnerProductSpace

namespace XY
namespace Current

section Charge

variable {I : Type} [Fintype I]

theorem integerCharge_neg (q : I → ℤ) : integerCharge (-q) = (integerCharge q)⁻¹ := by
  simp only [integerCharge,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem integerCharge_sub (q r : I → ℤ) :
    integerCharge (q-r) = integerCharge q / integerCharge r := by
  simp only [integerCharge,Pi.sub_apply,zpow_sub,Finset.prod_mul_distrib,
    Finset.prod_inv_distrib,div_eq_mul_inv]

variable [DecidableEq I]

theorem integerCharge_single (i : I) (n : ℕ) :
    integerCharge (Pi.single i (n : ℤ)) = evaluation i ^ n := by
  rw [integerCharge,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,zpow_natCast]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zpow_zero]

def dipole (x y : I) : I → ℤ := Pi.single x 1 - Pi.single y 1

theorem integerCharge_dipole (x y : I) :
    integerCharge (dipole x y) = evaluation x / evaluation y := by
  have he (i : I) : integerCharge (Pi.single i (1 : ℤ)) = evaluation i := by
    simpa only [Nat.cast_one,pow_one] using integerCharge_single i 1
  rw [dipole,integerCharge_sub,he,he]

end Charge

variable {Λ : Finset Site} {β : ℝ}

/-- Weight for a specified net outflow. The denominator is always the
zero-charge partition function, even in a nonzero sector. -/
def divergenceMass (c : Colour) (β : ℝ) (Λ : Finset Site) (d : ↥Λ → ℤ)
    (m : Multiplicity Λ) : ℝ :=
  if ∀ x : ↥Λ, divergence (extendCounts Λ m) x.val = d x then
    weight (rate (interaction c β Λ)) m / partition (bondCharge Λ) (interaction c β Λ) 1
  else 0

theorem neg_insertion_iff_divergence (m : Multiplicity Λ) (d : ↥Λ → ℤ) :
    integerCharge (-d) * monomial (direction (bondCharge Λ)) m = 1 ↔
      ∀ x : ↥Λ, divergence (extendCounts Λ m) x.val = d x := by
  rw [insertion_iff_divergence]
  apply forall_congr'
  intro x
  rw [Pi.neg_apply]
  omega

theorem mass_neg_integerCharge (c : Colour) (β : ℝ) (Λ : Finset Site)
    (d : ↥Λ → ℤ) (m : Multiplicity Λ) :
    mass (bondCharge Λ) (interaction c β Λ) (integerCharge (-d)) m =
      divergenceMass c β Λ d m := by
  rw [mass,sector,divergenceMass]
  split
  · rename_i h
    rw [ite_eq_left ((neg_insertion_iff_divergence m d).mp h)]
  · rename_i h
    rw [ite_eq_right (mt (neg_insertion_iff_divergence m d).mpr h),zero_div]

theorem divergenceMass_nonneg (c : Colour) (hβ : 0 ≤ β) (d : ↥Λ → ℤ)
    (m : Multiplicity Λ) : 0 ≤ divergenceMass c β Λ d m := by
  rw [← mass_neg_integerCharge]
  exact mass_nonneg _ (interaction_nonneg c hβ Λ) _ _

theorem divergenceMass_zero (c : Colour) (hβ : 0 ≤ β) (m : Multiplicity Λ) :
    divergenceMass c β Λ 0 m = (boxLaw c hβ Λ).toMeasure.real {m} := by
  rw [← mass_neg_integerCharge,neg_zero,boxLaw,law_mass]
  simp [integerCharge]

theorem hasSum_divergenceMass_fourier (c : Colour) (β : ℝ) (Λ : Finset Site) (d : ↥Λ → ℤ) :
    HasSum (divergenceMass c β Λ d)
      (fourier (bondCharge Λ) (interaction c β Λ) (integerCharge d)) := by
  have hs := hasSum_mass (bondCharge Λ) (interaction c β Λ) (integerCharge (-d))
  rw [funext (mass_neg_integerCharge c β Λ d),integerCharge_neg,fourier_inv] at hs
  exact hs

theorem hasSum_divergenceMass (c : Colour) (β : ℝ) (Λ : Finset Site) (d : ↥Λ → ℤ) :
    HasSum (divergenceMass c β Λ d) (moment (spinLaw c β Λ) (integerCharge d)).re := by
  have he : extendCharge (Finset.Subset.refl Λ) (integerCharge d) = integerCharge d := by
    apply DFunLike.ext
    intro y
    rfl
  rw [spinLaw_moment c β (Finset.Subset.refl Λ),he]
  exact hasSum_divergenceMass_fourier c β Λ d

theorem hasSum_divergenceMass_zero (c : Colour) (β : ℝ) (Λ : Finset Site) :
    HasSum (divergenceMass c β Λ 0) 1 := by
  have hs := hasSum_mass_one (bondCharge Λ) (interaction c β Λ)
  have he : integerCharge (-(0 : ↥Λ → ℤ)) = 1 := by simp [integerCharge]
  rw [← funext (mass_neg_integerCharge c β Λ 0),he]
  exact hs

theorem hasSum_divergenceMass_site (c : Colour) (β : ℝ) (x : ↥Λ) (n : ℕ) :
    HasSum (divergenceMass c β Λ (Pi.single x (n : ℤ)))
      (moment (spinLaw c β Λ) (siteCharge x.val ^ n)).re := by
  have hs := hasSum_divergenceMass_fourier c β Λ (Pi.single x (n : ℤ))
  have hx : ({x.val} : Finset Site) ⊆ Λ := Finset.singleton_subset_iff.mpr x.property
  have he : extendCharge hx (siteCharge x.val) = evaluation x := by
    apply DFunLike.ext
    intro y
    rfl
  rw [integerCharge_single] at hs
  rw [spinLaw_moment c β hx,extendCharge_pow,he]
  exact hs

theorem hasSum_divergenceMass_dipole (c : Colour) (β : ℝ) (x y : ↥Λ) :
    HasSum (divergenceMass c β Λ (dipole x y))
      (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(spinLaw c β Λ).toMeasure) := by
  have he : (moment (spinLaw c β Λ) (integerCharge (dipole x y))).re =
      ∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(spinLaw c β Λ).toMeasure := by
    rw [integerCharge_dipole,← readings_charge_one,readings]
    apply integral_congr_ae
    filter_upwards with σ
    rw [inner_eq]
    change re ((point (σ x.val) / point (σ y.val)) * 1) = _
    rw [mul_one]
  rw [← he]
  exact hasSum_divergenceMass c β Λ (dipole x y)

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
