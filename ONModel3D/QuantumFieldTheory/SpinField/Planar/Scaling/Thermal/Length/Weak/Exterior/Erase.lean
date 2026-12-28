module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gram

/-! Deleting the identified vertex also removes every incident physical interaction. The remaining four-point coefficient is bounded by the unwired one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY FixedCenter.Four
open NonGaussian.Bridge Arrival
open Ring.Patch (oneRoot)
open Thermal.Ring (identify shape_bound)
open Current.Twist.Row.Jump (four_formula)

namespace Exterior

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (g : NonGaussian.Bridge.Graph V E)

theorem project (π : V → I) (p : Charge V) (q : Charge I)
    (he : ∀ θ, p (θ ∘ π) = q θ) :
    fourier g.charge g.coupling p ≤ fourier (identify g π).charge g.coupling q := by
  have hc : Continuous fun z => (p z : ℂ) := continuous_subtypeVal.comp (map_continuous p)
  have hs := shape_bound g π q hc fun z θ => by
    rw [map_mul, he, mul_comm, Circle.coe_mul]
  simp only [Circle.norm_coe, integral_const, probReal_univ, one_smul, mul_one] at hs
  have hi := (hc.integrable_of_hasCompactSupport (μ := Word.law g.charge g.coupling)
    (.of_compactSpace _))
  rw [← Word.integral_charge]
  change (∫ z, (p z : ℂ).re ∂Word.law g.charge g.coupling) ≤ _
  exact (Complex.reCLM.integral_comp_comm hi).le.trans ((Complex.re_le_norm _).trans hs)

variable [DecidableEq V]

theorem erased_le (S : Finset V) (x v w : V) :
    four (identify g (oneRoot S)) (some v) (some w) (some x) (some x) erase ≤
      four g v w x x 1 := by
  let G := identify g (oneRoot S)
  let H := identify g some
  let J := G.weaken erase
  have he : XY.angleWeight G.charge J 1 = XY.angleWeight H.charge J 1 := by
    funext z
    rw [XY.angleWeight,XY.angleWeight]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    by_cases hl : g.left e ∈ S
    · have hz : J e = 0 := by simp [J,G,NonGaussian.Bridge.Graph.weaken,identify,oneRoot,hl,erase]
      rw [hz,zero_mul,zero_mul]
    by_cases hr : g.right e ∈ S
    · have hz : J e = 0 := by simp [J,G,NonGaussian.Bridge.Graph.weaken,identify,oneRoot,hr,erase]
      rw [hz,zero_mul,zero_mul]
    have hq : G.charge e = H.charge e := by
      simp [G,H,identify,NonGaussian.Bridge.Graph.charge,oneRoot,hl,hr]
    rw [hq]
  let p := evaluation (some v) * evaluation (some w) / (evaluation (some x) * evaluation (some x))
  let q := evaluation v * evaluation w / (evaluation x * evaluation x)
  have hEq : fourier G.charge J p = fourier H.charge J p := by
    rw [XY.fourier,XY.fourier,XY.coefficient,XY.coefficient,XY.partition,XY.partition,he]
  have hJ (e : E) : J e ≤ g.coupling e := by
    have h := G.weaken_mono erase_le e
    rw [NonGaussian.Bridge.Graph.weaken_one] at h
    exact h
  have h := project H (fun y => y.getD x) p q (fun _ => rfl)
  simp only [four_formula,erase,Pi.one_apply,Real.sqrt_one,one_mul,NonGaussian.Bridge.Graph.weaken_one]
  exact hEq.trans_le ((Word.fourier_mono H.charge (G.weaken_nonneg erase) hJ p).trans h)

theorem identified_mono [DecidableEq I] (π : V → I) (x v w : V) :
    four g v w x x 1 ≤ four (identify g π) (π v) (π w) (π x) (π x) 1 := by
  simp only [four_formula,Pi.one_apply,Real.sqrt_one,one_mul,NonGaussian.Bridge.Graph.weaken_one]
  exact project g π _ _ (fun _ => rfl)

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
