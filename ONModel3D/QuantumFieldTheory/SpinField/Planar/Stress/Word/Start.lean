module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular

/-!
# Starting antipodal estimate for the two cubic templates

At scale ratio 16k the spin positions and magnetic units have the
normalization of the given scaling limit. The radius threshold may
depend on k. This estimate precedes the choice of a fixed reference.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

private theorem template_start_aux
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hr : ∀ c, Tendsto (Start.response G K Δ B c) (𝓝[>] 0) (𝓝 1)) (c : Part) :
    ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (k * (16 * R.val)) - 1| ≤ d := by
  intro d hd
  have hspin := spinKernelLimit_of_conformal hν hS h
  have hratio := tendsto_splitMagnetic hν hS h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Start.measurement_start_of_response (hspin 2) (hspin 4) hm h.normalization hratio c
      (hr c) d hd)
  filter_upwards [eventually_ge_atTop N.val] with k hk
  have hn : N.val ≤ k * 16 := by omega
  let m : ℕ+ := ⟨k * 16, N.pos.trans_le hn⟩
  simpa only [m, PNat.mk_coe, Nat.mul_assoc] using hN m ((PNat.coe_le_coe _ _).mp hn)

/-- Pure magnetic four-point responses suffice to start both cubic tests. -/
theorem template_antipodal_start_of_response
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hr : ∀ c, Tendsto (Start.response (magneticExtension K) K Δ B c) (𝓝[>] 0) (𝓝 1)) (c : Part) :
    ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (k * (16 * R.val)) - 1| ≤ d :=
  template_start_aux hν hS h
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) hr c

/-- The only continuum stress inputs are the four-spin restriction, point
splitting and the mixed three-point normalization. -/
theorem template_antipodal_start_of_splitting
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ) (c : Part) :
    ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (k * (16 * R.val)) - 1| ≤ d :=
  template_start_aux hν hS h hm (Start.response_limit hs ht h.normalization
    ((by norm_num : (0 : ℝ) < 1 / 2).trans h.lower)) c

/-- The initial antipodal reading tends to one in the two prescribed limits.
No cylinder estimate, prediction bound or prior calibration is used here. -/
theorem template_antipodal_start (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T) (c : Part) :
    ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (k * (16 * R.val)) - 1| ≤ d :=
  template_antipodal_start_of_splitting hν hS h (hT.magnetization 4) hT.splitting hT.threePoint c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
