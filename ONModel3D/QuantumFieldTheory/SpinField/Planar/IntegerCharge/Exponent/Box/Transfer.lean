module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Panel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Average

/-! Choose the density of the marked set before fixing the error.
Averaging the two ordinary legs preserves that density and gives a
bound uniform over all admissible remote endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling.Collision Triple Filter
open Fusion (Slope)

variable {ν : State} {K : ℝ}

theorem transfer (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K) :
    Transfer ρ ν K := by
  obtain ⟨δ,D,hδ,hD,hp⟩ := panel ρ hν K hK
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  obtain ⟨F,hF,hl⟩ := point ρ hν hK hδ hD hε
  refine ⟨(F/δ + 2*D)/δ,by positivity,?_⟩
  filter_upwards [hp] with i hi
  obtain ⟨P,Q,Y,h⟩ := hi
  refine ⟨Y,average hν hδ (mul_pos zero_lt_two hD) hF h.1 h.2.1 h.2.2.1 ?_ (hl h)⟩
  exact fun u hu v hv => (h.2.2.2 u hu v hv).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
