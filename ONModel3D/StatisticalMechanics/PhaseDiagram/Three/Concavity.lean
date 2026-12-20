module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Balance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.EasyPlane
import Mathlib.Tactic.Ring

/-! Balanced real sources in os/contraction.md, lines 142–166. The axial
potentials enter the radial profiles. Matching the two source coefficients
represents the real field of strength proportional to the square root of t. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three

open MeasureTheory Set
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

variable {V E : Type} [Fintype V] [Fintype E] (G : Multi.EasyPlane V E)
    (W : V → ℝ → ℝ) (hc : ∀ i, Continuous (W i))
    (hq : ∀ i, ConcaveOn ℝ (Icc (-1 : ℝ) 1) (W i)) (s : ℝ) (hs : 0 ≤ s)

include hc hq hs

theorem concaveOn_rotor_Ici :
    ConcaveOn ℝ (Ici 0) (fun t => Real.log
      (∫ ω, G.weight ω * Real.exp (∑ i, (s * Real.sqrt t * (Multi.complexSpin (ω i)).re +
        W i (1 - 2 * (ω i).1.val))) ∂Multi.productLaw (fun _ => flat))) := by
  let w := fun i => profile (hc i) (hq i)
  let p := fun _ : V => s / 2
  have hp : 0 ≤ p := fun _ => div_nonneg hs zero_le_two
  have hr := G.rotating w p p
  have h₀ := G.partition_pos w
  rw [← hr.origin] at h₀
  refine ((G.ray w hp hp).concave h₀).congr ?_
  intro t ht
  apply congrArg Real.log
  rw [tilt_balanced hr (mem_Ici.mp ht)]
  have hf : Continuous (fun ω => G.weight ω *
      Real.exp (2 * Real.sqrt t * (Multi.EasyPlane.planeSource p ω).re)) :=
    G.continuous_weight.mul (continuous_const.mul
      (Complex.continuous_re.comp (Multi.EasyPlane.continuous_planeSource p))).rexp
  rw [integral_profile W hc hq hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Finset.sum_add_distrib, Real.exp_add, mul_assoc]
  have he : 2 * Real.sqrt t * (Multi.EasyPlane.planeSource p ω).re =
      ∑ i, s * Real.sqrt t * (Multi.complexSpin (ω i)).re := by
    rw [Multi.EasyPlane.planeSource, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul]
    unfold p
    ring
  rw [he]

theorem concaveOn_rotor :
    ConcaveOn ℝ (Ioi 0) (fun t => Real.log
      (∫ ω, G.weight ω * Real.exp (∑ i, (s * Real.sqrt t * (Multi.complexSpin (ω i)).re +
        W i (1 - 2 * (ω i).1.val))) ∂Multi.productLaw (fun _ => flat))) :=
  (concaveOn_rotor_Ici G W hc hq s hs).subset Ioi_subset_Ici_self (convex_Ioi _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three
end
