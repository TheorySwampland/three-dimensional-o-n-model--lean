module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Field
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Unique
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Result

/-! The covariance of the scaled spin component has the amplitude which is read
from the spin spectrum at zero momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open Amplitude (projector)
open scoped Topology

variable {N : ℕ+} {β A : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}

theorem tendsto_spin_pair (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hm : 0 < spontaneousMagnetization N β)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) (hA : HasSpinAmplitude ν e A)
    (y : SpinSpace N) (f g : RealTest) :
    Tendsto (fun r : Scale => ∫ σ, spinField (magnetization ν) y r f σ *
      spinField (magnetization ν) y r g σ ∂ν.toMeasure) atTop
        (𝓝 (A * projector e y y * newtonPair f g)) := by
  obtain ⟨B, _, _, _, hl⟩ := Amplitude.exists_tendsto_moment hβ hν e hm he
  have hB : HasSpinAmplitude ν e B := fun u v => by
    obtain ⟨F, hF, hr⟩ := hasSpinSymbols hβ hν u v
    exact ⟨F, hF, tendsto_symbol_of_moment hν.stationary hF hr (hl u v)⟩
  rw [hA.unique hN hB]
  exact hl y y f g

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
