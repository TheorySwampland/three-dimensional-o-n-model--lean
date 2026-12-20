module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Sampling
public import NonzeroQFT.SelectionSupport
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A compactly supported scalar test gives finitely many rotation angles
at every scale. The three-dimensional mesh for the Ward pairing is the
reciprocal of the physical scale, with no restriction to integer scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint exists_box_of_hasCompactSupport)

theorem samplePoint_eq_latticePoint (R : Scale) (x : Site) :
    samplePoint R x = latticePoint R.val⁻¹ x := by
  funext i
  exact div_eq_inv_mul _ _

theorem exists_sample_box (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ r : ℕ, ∀ x : Site, x ∉ box r → f (samplePoint R x) = 0 := by
  simp only [samplePoint_eq_latticePoint]
  exact exists_box_of_hasCompactSupport (inv_pos.mpr R.property) hf

def compactSample (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f)) : Site →₀ ℝ :=
  Finsupp.onFinset (box (exists_sample_box R f hf).choose) (fun x => f (samplePoint R x))
    fun x hx => by
      by_contra h
      exact hx ((exists_sample_box R f hf).choose_spec x h)

theorem compactSample_apply (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f)) (x : Site) :
    compactSample R f hf x = f (samplePoint R x) := rfl

variable {R : ℕ → Scale}

theorem tendsto_sample_tsum (hR : Tendsto R atTop atTop) (f : RealTest) :
    Tendsto (fun n => ∑' x : Site, ((R n).val⁻¹)^3 * f (samplePoint (R n) x))
      atTop (𝓝 (∫ y, f y)) := by
  let a (n : ℕ) : Critical.Spacing := ⟨(R n).val⁻¹,inv_pos.mpr (R n).property⟩
  have ha : Critical.Vanishing a := (tendsto_Ioi_atTop.mp hR).inv_tendsto_atTop
  have h := Critical.tendsto_grid (F := fun y => (f y : ℂ)) ha
    (Complex.continuous_ofReal.comp f.continuous) f (fun y => (Complex.norm_real _).le)
  rw [integral_complex_ofReal] at h
  apply tendsto_ofReal_iff.mp
  simpa only [a,samplePoint_eq_latticePoint,Complex.ofReal_tsum,Complex.ofReal_mul,
    Complex.real_smul] using h

theorem tendsto_sample_product (hR : Tendsto R atTop atTop) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun n => ((R n).val⁻¹)^3 * (∑ x ∈ (compactSample (R n) f hf).support,
      f (samplePoint (R n) x) * g (samplePoint (R n) x))) atTop (𝓝 (∫ y, f y * g y)) := by
  have h := tendsto_sample_tsum hR (SchwartzMap.smulLeftCLM ℝ f g)
  simp only [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,smul_eq_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Finset.mul_sum]
  apply tsum_eq_sum
  intro x hx
  have hz := Finsupp.notMem_support_iff.mp hx
  rw [← compactSample_apply (R n) f hf x,hz,zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
