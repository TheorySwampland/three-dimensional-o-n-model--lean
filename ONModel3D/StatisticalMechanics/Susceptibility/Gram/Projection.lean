module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Sign

/-! The weakened circle graph and its weighted endpoints expressed in the two
coordinate conventions of the planar label table. All labels keep their own
radius when some of the sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Gram

open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open PhaseDiagram.Decay.Product (value)
open Prediction hiding coord

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Bridge.Graph I E) (q f : I → ℝ)

omit [DecidableEq I] in
theorem value_eq (σ : I → Spin 2) :
    value 0 1 (profile f q) σ = planar f q (XY.points I σ) := by
  have he (s : Spin 2) : coord 0 1 s = (XY.point s : ℂ) := by
    rw [coord, mul_comm Complex.I]
    rfl
  simp only [value, profile, Complex.ofReal_mul, he, planar, Clone.amplitude, mul_assoc]
  rfl

theorem point_eq (a : I) (σ : I → Spin 2) :
    value 0 1 (profile (Pi.single a 1) q) σ = Clone.amplitude q (XY.points I σ) a := by
  rw [value_eq, planar, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Complex.ofReal_one, one_mul]
  exact fun x _ hx => by rw [Pi.single_eq_of_ne hx, Complex.ofReal_zero, zero_mul]

omit [Fintype I] in
theorem point_nonneg (a : I) : 0 ≤ profile (Pi.single a 1) q := by
  refine profile_nonneg (fun x => ?_) _
  rw [Pi.single_apply]
  exact ite_nonneg zero_le_one le_rfl

theorem one_end (a : I) (z : I → Circle) :
    Clone.term q (Pi.single a 1) 0 z = Clone.amplitude q z a := by
  simpa only [zero_add, Clone.term_zero, mul_one, Clone.single] using Clone.term_left q 0 0 z a

theorem two_ends (a b : I) (z : I → Circle) :
    Clone.term q (Pi.single a 1 + Pi.single b 1) 0 z =
      Clone.amplitude q z a * Clone.amplitude q z b := by
  rw [add_comm, show Pi.single a 1 = Clone.single a from rfl, Clone.term_left, one_end]

theorem chosen_one (a : I) :
    chosen g f q 0 1 (Pi.single a 1) = Chain.spread g f q a := by
  simp only [chosen, Sector.labelSum_zero, zero_add, Sector.labelSum_one, Sector.residual_single,
    Chain.spread]

theorem chosen_two (a b : I) :
    chosen g f q 0 2 (Pi.single a 1 + Pi.single b 1) = Bond.same g q f a b := by
  simp only [chosen, Sector.labelSum_zero, zero_add, Sector.labelSum_succ,
    Bond.same, Bond.four, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [add_comm (Pi.single y 1)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Gram
end
