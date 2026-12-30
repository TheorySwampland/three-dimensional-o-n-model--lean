module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Charged

/-! A remote nonnegative increase of the source changes a signed local
reading by at most the attenuation times its projected first moment.
The size of the added field cancels from the bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed
open Price (mean mean_eq mass mass_pos Charged)

variable {Ω : Finset Site} {a v : Site → ℝ} {R n : ℕ} {k U : ℝ} {F : Observable}

theorem weight_mul (Ω : Finset Site) (a v : Site → ℝ) (σ : SpinConfiguration 2) :
    Price.weight Ω (a+v) σ = Price.weight Ω v σ * Price.weight Ω a σ := by
  simp only [Price.weight,Gap.Screen.Positive.Exterior.signal,Pi.add_apply,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,Real.exp_zero,mul_one,add_mul,Finset.sum_add_distrib,Real.exp_add]
  exact mul_comm _ _

theorem mean_weight (Ω : Finset Site) (a v : Site → ℝ) :
    mean Ω a (Price.weight Ω v) = mass Ω (a+v) / mass Ω a := by
  simp only [mean_eq,mass,weight_mul]

theorem cov_source (Ω : Finset Site) (a v : Site → ℝ) (F : Observable) :
    cov Ω a F (Price.weight Ω v) =
      (mean Ω (a+v) F - mean Ω a F) * mean Ω a (Price.weight Ω v) := by
  rw [cov,sub_mul,mean_weight]
  congr 1
  rw [mean_eq,mean_eq,← mul_div_assoc,div_mul_cancel₀ _ (mass_pos _ _).ne']
  simp only [weight_mul,Pi.mul_apply,mul_assoc]

theorem Stack.change (h : Stack Ω a k R (n+1)) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k)
    (hf : Charged Ω (Ω ∩ box (8*R)) (Ω ∩ box R) a F U)
    (hv : 0 ≤ v) (hs : ∀ x ∉ Ω \ box (512*radius R (n+1)-1), v x = 0) :
    |mean Ω (a+v) F - mean Ω a F| ≤ attenuation k n * U := by
  let E := Ω \ box (8*radius R (n+1))
  have hs' : ∀ x ∉ E, v x = 0 := fun x hx => hs x fun he => hx
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega)) he)
  have he : mean E a (fun σ => |Price.weight Ω v σ|) ≤ mean Ω a (Price.weight Ω v) := by
    simp only [abs_of_pos (Price.weight_pos Ω v _)]
    exact ratio_le o (D := E) Finset.sdiff_subset ha hv hs'
  have hh := h.charged o hR ha hk hf
    (Charged.direct (Price.weight_bounded Ω v) (Price.weight_support Ω hs) he)
  have hp : 0 < mean Ω a (Price.weight Ω v) := by
    rw [mean_weight]
    exact div_pos (mass_pos _ _) (mass_pos _ _)
  rw [cov_source,abs_mul,abs_of_pos hp] at hh
  exact le_of_mul_le_mul_right hh hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
