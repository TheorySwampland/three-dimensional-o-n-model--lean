module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.StencilWindow
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardGrid
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! The sample and each first difference vanish outside one common window.
The mean value formula bounds the slope there by the supremum of the
derivative, uniformly in the coordinate direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open QFTInfra.Foundation
open QFTModel.ONModel3D.StatisticalMechanics
open Critical (RealTest Spacing)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

private theorem abs_gridSlope_le (R : Scale) (f : RealTest) (i : Fin 3) (x : Site) :
    |gridSlope R f i x| ≤
      SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ (Point 2) ℝ f) := by
  obtain ⟨z,_,hz⟩ := gridSlope_eq_fderiv R f i x
  rw [hz, ← Real.norm_eq_abs]
  refine ((fderiv ℝ f z).le_opNorm _).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]
  exact SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.fderivCLM ℝ (Point 2) ℝ f) z

private theorem sample_eq_zero_outside (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f))
    {x : Site} (hx : x ∉ stencilWindow R f hf) :
    f (samplePoint R x) = 0 ∧ ∀ i : Fin 3, gridSlope R f i x = 0 := by
  have hz : f (samplePoint R x) = 0 := Finsupp.notMem_support_iff.mp
    (show x ∉ (compactSample R f hf).support from fun h => hx (support_subset_stencilWindow R f hf h))
  refine ⟨hz,fun i => ?_⟩
  have hy : x + Pi.single i 1 ∉ (compactSample R f hf).support := by
    intro h
    have he : (x,i) ∈ incidentBonds (compactSample R f hf).support := mem_incident.mpr (.inr h)
    exact hx (neighborhood_subset_stencilWindow R f hf (endpoints_mem he).1)
  rw [gridSlope, hz, ← compactSample_apply R f hf, Finsupp.notMem_support_iff.mp hy,
    sub_self, mul_zero]

theorem exists_difference_bound (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ D : ℝ, 0 < D ∧ ∀ a : Spacing, a.val ≤ 1 →
      (∑' z : Site, |f (latticePoint a.val z)|) ≤ D / a.val^3 ∧
      ∀ i : Fin 3, (∑' z : Site,
        |f (latticePoint a.val (z + Pi.single i 1)) - f (latticePoint a.val z)|) ≤ D / a.val^2 := by
  obtain ⟨C,hC,H⟩ := exists_stencilWindow_bound f hf
  let M := max (SchwartzMap.seminorm ℝ 0 0 f)
    (SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ (Point 2) ℝ f))
  have hM : 0 ≤ M := le_max_of_le_left (apply_nonneg _ _)
  refine ⟨C*M+1,by positivity,fun a ha => ?_⟩
  let R : Scale := ⟨a.val⁻¹,inv_pos.mpr a.property⟩
  have hR : 1 ≤ R.val := (one_le_inv₀ a.property).mpr ha
  have hp (z : Site) : samplePoint R z = latticePoint a.val z := by
    rw [samplePoint_eq_latticePoint]
    simp only [R, inv_inv]
  have hsum (u : Site → ℝ) (hu : ∀ z, |u z| ≤ M)
      (hz : ∀ z ∉ stencilWindow R f hf, u z = 0) :
      (∑' z, |u z|) ≤ (C*M+1) / a.val^3 := by
    rw [tsum_eq_sum (s := stencilWindow R f hf) (fun z h => by rw [hz z h, abs_zero])]
    refine (Finset.sum_le_sum (fun z _ => hu z)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (H R hR) hM).trans ?_
    change C * (a.val⁻¹)^3 * M ≤ _
    rw [inv_pow, mul_right_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg a.property.le _)
  constructor
  · have h := hsum (fun z => f (samplePoint R z))
      (fun z => (Real.norm_eq_abs _).symm.trans_le
        (le_max_of_le_left (SchwartzMap.norm_le_seminorm ℝ f (samplePoint R z))))
      (fun _ hz => (sample_eq_zero_outside R f hf hz).1)
    simpa only [hp] using h
  · intro i
    have h := hsum (gridSlope R f i) (fun z => le_max_of_le_right (abs_gridSlope_le R f i z))
      (fun _ hz => (sample_eq_zero_outside R f hf hz).2 i)
    simp only [gridSlope, hp, abs_mul, abs_of_pos R.property, tsum_mul_left] at h
    refine ((inv_mul_le_iff₀ a.property).mp h).trans_eq ?_
    have ha' := a.property.ne'
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
