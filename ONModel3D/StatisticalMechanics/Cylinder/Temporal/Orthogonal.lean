module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.CenteredMode
import Mathlib.Tactic

/-! Orthogonality of the centered Fourier amplitudes in the field
ensemble. All residues, including zero and the half-periods, are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}
open Shape (ensemble mode represent centered spectrum)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (character transform character_add character_neg character_comm sum_character)
open QuantumFieldTheory.SpinField.Critical.Activation (stationary_fieldLaw)
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
  (integral_fieldLaw_zero_of_flip flipSites doubleFlip_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open PhaseDiagram (torusShift)

theorem mode_neg (β ρ m t : ℝ) (i : Fin N) (p : Box L M) (σ : Box L M → Spin N) :
    mode N L β ρ m M t i (-p) σ = conj (mode N L β ρ m M t i p σ) := by
  simp only [mode,transform,map_sum,map_mul,Complex.conj_ofReal,character_comm (-p),
    character_neg,character_comm _ p]

theorem mode_shift (β ρ m t : ℝ) (i : Fin N) (p y : Box L M) (σ : Box L M → Spin N) :
    mode N L β ρ m M t i p (torusShift y σ) =
      character y (-p) * mode N L β ρ m M t i p σ := by
  simp only [mode,transform,Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (centered N L β ρ m M t i σ (y+x) : ℂ) * character p x =
    character y (-p) * ((centered N L β ρ m M t i σ (y+x) : ℂ) * character p (y+x))
  rw [mul_left_comm,character_neg,character_comm y p,character_add,← mul_assoc (conj _),
    mul_comm (conj _),FixedCenter.Large.Spectrum.character_mul_conj,one_mul]

private theorem different_frequency (β ρ m t : ℝ) (i j : Fin N) {p q : Box L M} (hp : p ≠ q) :
    (∫ σ, mode N L β ρ m M t i p σ * conj (mode N L β ρ m M t j q σ)
      ∂ensemble N L β ρ m M t) = 0 := by
  let F (σ : Box L M → Spin N) :=
    mode N L β ρ m M t i p σ * conj (mode N L β ρ m M t j q σ)
  have hc : Continuous F := (Shape.continuous_mode β ρ m t i p).mul
    (Shape.continuous_mode β ρ m t j q).star
  have hs (y : Box L M) :
      character y (-p+q) * (∫ σ, F σ ∂ensemble N L β ρ m M t) =
        ∫ σ, F σ ∂ensemble N L β ρ m M t := by
    have ht := stationary_fieldLaw β (prismMap (M * L.val) L.val) (0 : Fin N)
      (Shape.field L ρ m t) y
    have he (σ : Box L M → Spin N) : F (torusShift y σ) = character y (-p+q) * F σ := by
      simp only [F,mode_shift,map_mul,character_add,character_neg,starRingEnd_self_apply]
      ring
    rw [← integral_const_mul]
    simp_rw [← he]
    rw [← integral_map ht.aemeasurable hc.aestronglyMeasurable,ht.map_eq]
  have ha := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => hs y)
  rw [← Finset.sum_mul,sum_character,ite_eq_right (show -p+q ≠ 0 by
    intro h; exact hp (neg_add_eq_zero.mp h)),zero_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero (α := Box L M))

private theorem complex_flip (β ρ m t : ℝ) {i : Fin N} (hi : 0 ≠ i)
    {F : (Box L M → Spin N) → ℂ} (hc : Continuous F)
    (hs : ∀ σ, F (flipSites i i (fun _ => false) (fun _ => true) σ) = -F σ) :
    (∫ σ, F σ ∂ensemble N L β ρ m M t) = 0 := by
  have h : Integrable F (ensemble N L β ρ m M t) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply Complex.ext
  · refine (integral_re h).symm.trans ?_
    refine integral_fieldLaw_zero_of_flip β _ _ hi hi false true
      (F := fun σ => (F σ).re) (fun σ => ?_)
    rw [hs,Complex.neg_re]
  refine (integral_im h).symm.trans ?_
  refine integral_fieldLaw_zero_of_flip β _ _ hi hi false true
    (F := fun σ => (F σ).im) (fun σ => ?_)
  rw [hs,Complex.neg_im]

private theorem mode_flip (β ρ m t : ℝ) {i : Fin N} (hi : 0 ≠ i)
    (k : Fin N) (p : Box L M) (σ : Box L M → Spin N) :
    mode N L β ρ m M t k p (flipSites i i (fun _ => false) (fun _ => true) σ) =
      if k = i then -mode N L β ρ m M t k p σ else mode N L β ρ m M t k p σ := by
  by_cases h : k = i
  · subst k
    simp [mode,transform,centered,flipSites,doubleFlip_apply,sign,Ne.symm hi,Finset.sum_neg_distrib]
  simp [mode,transform,centered,flipSites,doubleFlip_apply,sign,h]

theorem orthogonal (β ρ m t : ℝ) (i j : Fin N) (p q : Box L M) :
    (∫ σ, mode N L β ρ m M t i p σ * conj (mode N L β ρ m M t j q σ)
      ∂ensemble N L β ρ m M t) =
      if i = j ∧ p = q then
        ((Shape.volume L M * spectrum N L β ρ m M t i (represent L M p) : ℝ) : ℂ)
      else 0 := by
  by_cases hp : p = q
  · subst q
    by_cases hi : i = j
    · subst j
      rw [ite_eq_left ⟨rfl,rfl⟩]
      simp only [Complex.mul_conj,integral_complex_ofReal,Shape.mode_spectrum]
    rw [ite_eq_right (fun h => hi h.1)]
    have hc := (Shape.continuous_mode β ρ m t i p).mul
      (Shape.continuous_mode β ρ m t j p).star
    by_cases h : 0 = i
    · have hj : 0 ≠ j := fun hj => hi (h.symm.trans hj)
      refine complex_flip β ρ m t (i := j) hj hc (fun σ => ?_)
      rw [mode_flip β ρ m t (i := j) hj,ite_eq_right hi,
        mode_flip β ρ m t (i := j) hj,ite_eq_left rfl,map_neg,mul_neg]
    refine complex_flip β ρ m t h hc (fun σ => ?_)
    rw [mode_flip β ρ m t h,ite_eq_left rfl,mode_flip β ρ m t h,ite_eq_right (Ne.symm hi),neg_mul]
  rw [ite_eq_right (fun h => hp h.2)]
  exact different_frequency β ρ m t i j hp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
