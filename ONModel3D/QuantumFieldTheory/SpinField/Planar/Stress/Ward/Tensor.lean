module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Global
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Uniform.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Uniform.Limit

/-!
# The local action of stress on a second tensor

Move the charge of the passive pair to the magnetic spectators
before collapsing it. The global one-tensor identity then returns
the charge to the passive tensor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

namespace StressAction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {n : ℕ}
    {A : Tensor} {y : Config 2 (n+1)} {g : Point 2 → ℝ} {V : Point 2 → Point 2}

theorem charge_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hA : A.IsSymm) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h₀ : g =ᶠ[𝓝 (y 0)] fun _ => 1)
    (he : ∀ j : Fin n, g =ᶠ[𝓝 (y j.succ)] fun _ => 0) :
    Tendsto (fun t => pairCharge K Δ B t A l y V g) (𝓝[>] 0)
      (𝓝 (∫ x, double (Multiple.kernel ν z Δ B) A l y (weight V g x) x)) := by
  have hG := (Multiple.conformal hν hS h ht B).stress
  have hF := Single.fields hν hS h (Single.conserved hν hS h B)
  have hi := band_separated hy hg hc h₀ he
  have hL := compact_band hc
  have hf := (Uniform.pair_distinct hL hi).mono fun _ hq =>
    pairCharge_eq hF A l hV hg hc hq
  have hu := pairWord_uniform_moving hν hS h ht B A hA l y (weight V g)
    hL hi (continuous_weight hg hV)
  rw [← double_restrict hG A l hy V g]
  exact (setIntegral_limit hL (hf.mono fun _ hu' => hu'.1) hu).congr'
    (hf.mono fun _ hu' => hu'.2)

theorem tensor_law (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    TensorLaw (Multiple.kernel ν z Δ B) := by
  intro n A l y V g hA hy hV hk hg hc h₀ he
  have hL : Single.LocalLaw (Shear.Single.ordered K Δ B) K Δ := Single.localLaw hν hS h hB hl
  have hM : MagneticIdentity K Δ := magnetic_identity hν hS h
  have hG := Multiple.conformal hν hS h ht B
  have hr := tensor_identity hG A l hy hV hk
  have ha := tendsto_finsetSum Finset.univ fun j _ =>
    pair_localAction hν hS h ht B hA l hy V j
  rw [eq_neg_of_add_eq_zero_left hr]
  refine tendsto_nhds_unique (charge_limit hν hS h ht B hA l hy hV hg hc h₀ he) ?_
  refine ha.neg.congr' ?_
  filter_upwards [pair_distinct hy, pair_captured h₀ he] with t hi hv
  exact (finite_charge hL hM A l hV hk hg hc hi
    (fun i => (h.analytic _ _ _ (hi i)).differentiableAt) hv).symm

end StressAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
