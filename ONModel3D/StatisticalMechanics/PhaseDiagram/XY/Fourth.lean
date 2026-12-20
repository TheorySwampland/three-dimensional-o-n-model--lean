module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! The fourth-charge input for the ordered double-current argument.
The estimate is first proved with the fixed aligned boundary and then
passed to the thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {S Λ : Finset Site} {β : ℝ}

theorem extendCharge_pow (h : S ⊆ Λ) (p : Charge ↥S) (n : ℕ) :
    extendCharge h (p^n) = (extendCharge h p)^n := by
  apply DFunLike.ext
  intro x
  change (p ^ n) (fun i => x ⟨i.val,h i.property⟩) = _
  rw [ContinuousMonoidHom.pow_apply,ContinuousMonoidHom.pow_apply]
  rfl

theorem plusLaw_moment (β : ℝ) (h : S ⊆ Λ) (p : Charge ↥S) :
    (moment (plusLaw β Λ) p).re =
      fourier (bondCharge Λ) (fun _ => β) (extendCharge h p) := by
  rw [← readings_charge_one,readings,plusLaw,integral_updateLaw,resample_charge β h,
    aligned_bondPhase,fourier_eq]

theorem freeLaw_moment (β : ℝ) (h : S ⊆ Λ) (p : Charge ↥S) :
    (moment (freeLaw β Λ) p).re =
      fourier (bondCharge Λ) (freeCoupling β Λ Λ) (extendCharge h p) := by
  rw [← readings_charge_one,readings_free β h (Finset.Subset.refl Λ),fourier_eq]

theorem plusLaw_power (hβ : 0 ≤ β) (h : S ⊆ Λ) (p : Charge ↥S) (n : ℕ) :
    (moment (plusLaw β Λ) p).re ^ (n^2) ≤ (moment (plusLaw β Λ) (p^n)).re := by
  rw [plusLaw_moment β h,plusLaw_moment β h,extendCharge_pow]
  exact fourier_power_le _ (fun _ => hβ) _ n

theorem freeLaw_power (hβ : 0 ≤ β) (h : S ⊆ Λ) (p : Charge ↥S) (n : ℕ) :
    (moment (freeLaw β Λ) p).re ^ (n^2) ≤ (moment (freeLaw β Λ) (p^n)).re := by
  rw [freeLaw_moment β h,freeLaw_moment β h,extendCharge_pow]
  exact fourier_power_le _ (freeCoupling_nonneg hβ _ _) _ n

theorem continuous_moment_re (p : Charge ↥S) :
    Continuous fun μ => (moment μ p).re := by
  simp only [← readings_charge_one]
  exact ProbabilityMeasure.continuous_integral_continuousMap _

theorem plusState_power (hβ : 0 ≤ β) (p : Charge ↥S) (n : ℕ) :
    (moment (plusState β) p).re ^ (n^2) ≤ (moment (plusState β) (p^n)).re :=
  (isClosed_le ((continuous_moment_re p).pow _) (continuous_moment_re (p^n))).mem_of_tendsto
    (tendsto_plusLaw hβ eventually_subset_box)
    ((eventually_subset_box S).mono fun _ h => plusLaw_power hβ h p n)

theorem freeState_power (hβ : 0 ≤ β) (p : Charge ↥S) (n : ℕ) :
    (moment (freeState β) p).re ^ (n^2) ≤ (moment (freeState β) (p^n)).re :=
  (isClosed_le ((continuous_moment_re p).pow _) (continuous_moment_re (p^n))).mem_of_tendsto
    (tendsto_freeLaw hβ eventually_subset_box)
    ((eventually_subset_box S).mono fun _ h => freeLaw_power hβ h p n)

def siteCharge (x : Site) : Charge ↥({x} : Finset Site) :=
  evaluation ⟨x,Finset.mem_singleton_self x⟩

theorem plus_siteCharge (hβ : 0 ≤ β) (x : Site) :
    (moment (plusState β) (siteCharge x)).re = spontaneousMagnetization 2 β := by
  rw [← readings_charge_one,siteCharge,charge_site_eq,
    (translationInvariant_iff _).mp (plus_stationary hβ) x,readings_directionTest,plus_mean hβ,
    inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]

theorem plus_site_power (hβ : 0 ≤ β) (x : Site) (n : ℕ) :
    spontaneousMagnetization 2 β ^ (n^2) ≤ (moment (plusState β) (siteCharge x ^ n)).re := by
  rw [← plus_siteCharge hβ x]
  exact plusState_power hβ _ n

theorem plus_fourth_pos (hβ : 0 ≤ β) (hm : 0 < spontaneousMagnetization 2 β) (x : Site) :
    0 < (moment (plusState β) (siteCharge x ^ 4)).re :=
  (pow_pos hm _).trans_le (plus_site_power hβ x 4)

theorem eventually_plus_fourth (hβ : 0 ≤ β) (hm : 0 < spontaneousMagnetization 2 β) (x : Site) :
    ∀ᶠ r in atTop, spontaneousMagnetization 2 β ^ 16 / 2 <
      (moment (plusLaw β (box r)) (siteCharge x ^ 4)).re := by
  have h : spontaneousMagnetization 2 β ^ 16 / 2 <
      (moment (plusState β) (siteCharge x ^ 4)).re :=
    (half_lt_self (pow_pos hm _)).trans_le (plus_site_power hβ x 4)
  exact (((continuous_moment_re (siteCharge x ^ 4)).tendsto _).comp
    (tendsto_plusLaw hβ eventually_subset_box)).eventually (lt_mem_nhds h)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
