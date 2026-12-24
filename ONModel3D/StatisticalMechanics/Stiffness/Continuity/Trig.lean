module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Torus
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Series
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Disk

/-! Quadratic forms of a lattice kernel are weighted integrals of its density,
and resolvents of a character are summed term by term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory
open scoped ComplexConjugate

variable {ι : Type*} {c : Site → ℝ} {G : Torus → ℝ}

/-- A finite trigonometric polynomial with frequencies `z i`. -/
def poly (S : Finset ι) (g : ι → ℂ) (z : ι → Site) (t : Torus) : ℂ := ∑ i ∈ S, g i * wave (z i) t

theorem continuous_poly (S : Finset ι) (g : ι → ℂ) (z : ι → Site) : Continuous (poly S g z) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_wave (z i))

/-- A squared polynomial is an integrable weight for every integrable density. -/
theorem Density.integrable_mul (h : Density c G) {f : Torus → ℝ} (hf : Continuous f) :
    Integrable (fun t => f t * G t) haar := by
  obtain ⟨M,hM⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact h.integrable.bdd_mul hf.aestronglyMeasurable
    (.of_forall fun t => hM _ (Set.mem_range_self t))

theorem Density.quadratic (h : Density c G) (S : Finset ι) (g : ι → ℂ) (z : ι → Site) (x : Site) :
    (∫ t, wave x t * ((‖poly S g z t‖ ^ 2 * G t : ℝ) : ℂ) ∂haar) =
      ∑ i ∈ S, ∑ l ∈ S, g i * conj (g l) * (c (z i - z l + x) : ℂ) := by
  have he (t : Torus) : wave x t * ((‖poly S g z t‖ ^ 2 * G t : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ l ∈ S, g i * conj (g l) * (wave (z i - z l + x) t * (G t : ℂ)) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',poly,map_sum,
      Finset.sum_mul_sum]
    simp only [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [wave_add,sub_eq_add_neg,wave_add,wave_neg,map_mul]
    ring
  have hi (i l : ι) : Integrable (fun t => g i * conj (g l) *
      (wave (z i - z l + x) t * (G t : ℂ))) haar :=
    (integrable_wave_mul h.integrable.ofReal _).const_mul _
  simp only [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hi i l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => hi i l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul,h.value]

variable {H : Torus → ℂ} {v : Site} {w : ℂ}

theorem hasSum_resolvent (hH : Integrable H haar) (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ => w ^ j * ∫ t, wave v t ^ j * H t ∂haar)
      (∫ t, (1 - w * wave v t)⁻¹ * H t ∂haar) := by
  have h := hasSum_integral_series (continuous_wave v).aestronglyMeasurable
    (fun t => (norm_wave v t).le) hH (q := fun j => w ^ j)
    (by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw)
  convert h using 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  simp only [← mul_pow]
  rw [tsum_pow_eq (by rwa [norm_mul,norm_wave,mul_one])]

theorem norm_resolvent_lt (hw : ‖w‖ < 1) (t : Torus) : ‖w * wave v t‖ < 1 := by
  rwa [norm_mul,norm_wave,mul_one]

theorem continuous_resolvent (hw : ‖w‖ < 1) (v : Site) :
    Continuous fun t => (1 - w * wave v t)⁻¹ :=
  (continuous_const.sub (continuous_const.mul (continuous_wave v))).inv₀
    fun t => one_sub_ne_zero (norm_resolvent_lt hw t)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
