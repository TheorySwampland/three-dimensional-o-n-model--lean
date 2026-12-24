module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Visit
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation
import Mathlib.Tactic.Abel

/-! The remote-sink limit for the source with two positive legs at x
and one negative leg at the origin. Only zero-field coefficients enter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]

namespace Separation

theorem reach (x : Site) :
    ∃ (L : Finset LatticeBond) (m : Counts L), sector L m = evaluation x / evaluation 0 := by
  let P (y : Site) := ∀ᶠ L : Finset LatticeBond in atTop,
    ∃ m : Counts L, sector L m = evaluation y / evaluation 0
  have h₀ : P 0 := Eventually.of_forall fun L => ⟨0,by rw [sector,Current.monomial_zero,div_self']⟩
  have hs (y : Site) (i : Fin 3) : P (y + Pi.single i 1) = P y := by
    let z := y + Pi.single i (1:ℤ)
    have ht (L : Finset LatticeBond) (h : (y,i) ∈ L) :
        (∃ m : Counts L, sector L m = evaluation z / evaluation 0) ↔
        ∃ m : Counts L, sector L m = evaluation y / evaluation 0 := by
      let e : ↥L := ⟨(y,i),h⟩
      constructor
      · rintro ⟨m,hm⟩
        refine ⟨Pi.single (e,true) 1 + m,?_⟩
        rw [sector_add,hm,sector,Current.monomial_single,pow_one]
        exact div_mul_div_cancel _ _ _
      · rintro ⟨m,hm⟩
        refine ⟨Pi.single (e,false) 1 + m,?_⟩
        rw [sector_add,hm,sector,Current.monomial_single,pow_one]
        change (evaluation y / evaluation z)⁻¹ * _ = _
        rw [inv_div,div_mul_div_cancel]
    have he := eventually_ge_atTop ({(y,i)} : Finset LatticeBond)
    exact propext ⟨fun hz => (hz.and he).mono fun L h =>
      (ht L (h.2 (Finset.mem_singleton_self _))).mp h.1,fun hy => (hy.and he).mono fun L h =>
        (ht L (h.2 (Finset.mem_singleton_self _))).mpr h.1⟩
  have h : P x := (constant_of_add_step P hs x).symm ▸ h₀
  exact h.exists

theorem visit_limit (x : Site) :
    ∃ a : ℝ, Tendsto (fun b => Arm.visitMoment (freeState β) x b /
      spinTwoPoint (freeState β) b) cofinite (𝓝 a) := by
  obtain ⟨L,m,hm⟩ := reach x
  obtain ⟨a,ha⟩ := source_limit (β := β) L (m+m)
  refine ⟨a,ha.congr fun b => ?_⟩
  rw [source,sector_add,hm]
  refine congrArg (· / twoPoint (freeState β) b) ?_
  rw [show evaluation x / evaluation (0:Site) * (evaluation x / evaluation 0) *
      (evaluation 0 / evaluation b) = evaluation x ^ 2 / (evaluation 0 * evaluation b) by
    rw [sq]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel]
  rfl

end Separation

variable (β) in
theorem Arm.boundary_visit : ∃ P, Arm.IsVisit β P := by
  choose P h using Separation.visit_limit (β := β)
  exact ⟨P,h⟩

theorem Arm.exists_visit : ∃ P, Arm.IsVisit betaChi P := Arm.boundary_visit betaChi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
