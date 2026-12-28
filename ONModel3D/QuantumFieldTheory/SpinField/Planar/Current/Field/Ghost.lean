module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Harmonic
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Relative
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit

/-! A real field leg is a single charge at the common ghost vertex.
Keep the leg in the same graph when applying both the marked triangle
and the bound on the remainder after the first visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Ghost

open NonGaussian StatisticalMechanics
open StatisticalMechanics.Susceptibility
open PhaseDiagram.XY (Charge evaluation fourier)
open Average.Rotor (relative)
open Bridge (pairResponse pairResponse_eq response_comm)

variable {V E : Type} [Fintype V] [Fintype E] (R : Average.Rotor V E)

theorem read (P : Charge (Option V)) (p : Charge V)
    (he : ∀ z, P z = p (relative V z)) :
    fourier R.graph.charge R.graph.coupling P = R.read p := by
  simpa only [Average.Rotor.extend_one,Bridge.Graph.weaken_one,Average.Rotor.weaken_one]
    using R.fourier_relative 1 P p he

theorem field (x : V) : Bridge.response R.graph 1 (some x) none = R.moment x 1 := by
  rw [Bridge.response_one, Average.Rotor.moment,pow_one]
  exact read R _ _ fun _ => rfl

theorem ordinary (x y : V) :
    Bridge.response R.graph 1 (some x) (some y) = R.read (evaluation x / evaluation y) := by
  rw [Bridge.response_one]
  exact read R _ _ fun _ => (div_div_div_cancel_right ..).symm

theorem double (x : V) :
    pairResponse R.graph 1 none none (some x) = R.moment x 2 := by
  simp only [pairResponse_eq,Pi.one_apply,Real.sqrt_one,one_mul,Bridge.Graph.weaken_one]
  rw [Average.Rotor.moment,Average.Rotor.read,← PhaseDiagram.XY.Current.fourier_inv
    _ _ (evaluation x ^ 2)]
  change _ = R.read _
  refine read R _ _ fun z => ?_
  change z none * z none / (z (some x)) ^ 2 = ((z (some x) / z none) ^ 2)⁻¹
  rw [div_pow,inv_div,sq (z none)]

theorem leg (x y : V) :
    pairResponse R.graph 1 none (some y) (some x) =
      R.read (evaluation x ^ 2 / evaluation y) := by
  simp only [pairResponse_eq,Pi.one_apply,Real.sqrt_one,one_mul,Bridge.Graph.weaken_one]
  rw [Average.Rotor.read,← PhaseDiagram.XY.Current.fourier_inv _ _ (evaluation x ^ 2 / evaluation y)]
  change _ = R.read _
  refine read R _ _ fun z => ?_
  change z none * z (some y) / z (some x)^2 =
    ((z (some x) / z none)^2 / (z (some y) / z none))⁻¹
  rw [inv_div,div_pow,div_div_div_comm,sq (z none),← div_div,div_self',one_div,div_inv_eq_mul]
  rw [mul_div_assoc, mul_comm]

theorem triangle (x y : V) :
    R.moment x 2 * R.read (evaluation x / evaluation y) ≤
      2 * R.moment x 1 * R.read (evaluation x ^ 2 / evaluation y) := by
  have ht := Bridge.pairResponse_triangle R.graph (q := 1) zero_le_one
    none none (some y) (some x)
  rw [double,response_comm _ _ (some y),ordinary,response_comm _ _ none,field,leg] at ht
  exact ht.trans_eq (by ring)

theorem upper [DecidableEq V] (x y : V) :
    R.read (evaluation x ^ 2 / evaluation y) ≤ R.moment x 1 * R.read (evaluation x / evaluation y) := by
  have ht := Bridge.pairResponse_le_product R.graph (q := 1) zero_le_one
    none (some y) (some x)
  rw [leg,response_comm _ _ none,field,ordinary] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Ghost
end
