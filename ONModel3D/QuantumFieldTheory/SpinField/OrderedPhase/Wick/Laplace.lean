module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic
public import NonzeroQFT.HankelPacket
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The negative Laplacian is continuous on real Schwartz tests and
commutes with translation in either displacement convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation LineDeriv
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)

def negativeLaplaceCLM : RealTest →L[ℝ] RealTest :=
  -∑ i : Fin 3, (axisDerivative i).comp (axisDerivative i)

theorem negativeLaplaceCLM_apply (f : RealTest) :
    negativeLaplaceCLM f = negativeLaplace f := by
  simp only [negativeLaplaceCLM,neg_apply,sum_apply,ContinuousLinearMap.comp_apply,
    axisDerivative,lineDerivOpCLM_apply,negativeLaplace]

theorem lineDerivOp_shiftProbe (v x : Point 2) (f : RealTest) :
    ∂_{v} (shiftProbe x f) = shiftProbe x (∂_{v} f) := by
  apply SchwartzMap.ext
  intro y
  change fderiv ℝ (fun z => f (z - x)) y v = fderiv ℝ f (y - x) v
  rw [fderiv_comp_sub]

theorem axisDerivative_shiftProbe (i : Fin 3) (x : Point 2) (f : RealTest) :
    axisDerivative i (shiftProbe x f) = shiftProbe x (axisDerivative i f) :=
  lineDerivOp_shiftProbe (Pi.single i 1) x f

theorem negativeLaplace_shiftProbe (x : Point 2) (f : RealTest) :
    negativeLaplace (shiftProbe x f) = shiftProbe x (negativeLaplace f) := by
  simp only [negativeLaplace,lineDerivOp_shiftProbe]
  simp only [shiftProbe,map_neg,map_sum]

theorem negativeLaplace_shifted (x : Newton.Space) (f : RealTest) :
    negativeLaplace (shifted x f) = shifted x (negativeLaplace f) :=
  negativeLaplace_shiftProbe (-x.ofLp) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
