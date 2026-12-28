module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Global.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Global.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-! # Global conformal Ward identities for scalar words and one stress tensor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open ScalarStressKernel (dimension transform)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {V U : Point 2 → Point 2}

open Global
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

/-- The linear variation vanishes for every smooth conformal Killing
field once it vanishes along the four families of primary curves. -/
theorem Global.Linear.vanish {F : (Point 2 → Point 2) → ℝ}
    (hf : Global.Linear F) (hv : ContDiff ℝ ∞ V) (hk : Killing V)
    (h : ∀ {U : Point 2 → Point 2}, Curve U → F U = 0) : F V = 0 := by
  have h0 := hk.induction hv (fun U => ContDiff ℝ ∞ U ∧ F U = 0)
    (fun _ _ hu hw => ⟨hu.1.add hw.1, by rw [hf.add hu.1 hw.1, hu.2, hw.2, add_zero]⟩)
    (fun r _ hu => ⟨contDiff_const.smul hu.1, by rw [hf.smul hu.1, hu.2, mul_zero]⟩)
    (fun c => ⟨contDiff_const,h (Curve.translation c)⟩)
    ⟨contDiff_id,h Curve.dilation⟩
    (fun j k => ⟨rotate_smooth j k,h (Curve.rotate j k)⟩)
    (fun j => ⟨special_smooth j,h (Curve.special j)⟩)
  exact h0.2

theorem tensor_identity (hc : G.IsConformal (fun _ => Δ)) : TensorIdentity G Δ := by
  intro m A l y V hy hv hk
  have ht := Linear.sum (T := fun i : Fin m => fun U =>
    localAction Δ (word G A l) y U i.succ) (fun i => Linear.slot _ _ _ i.succ)
  exact ((Linear.head hc A l hy).plus ht).vanish hv hk fun {_} P => P.tensor hc A l hy

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem magnetic_identity (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : MagneticIdentity K Δ := by
  have hc := magneticExtension_conformal hν hS h
  intro m l y V hy hv hk
  have ht := Linear.sum (T := fun i : Fin m => fun U => localAction Δ (K m l) y U i)
    (fun i => Linear.slot _ _ _ i)
  refine ht.vanish hv hk ?_
  intro U P
  simpa only [magneticExtension_spin] using P.scalar hc l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction
end
