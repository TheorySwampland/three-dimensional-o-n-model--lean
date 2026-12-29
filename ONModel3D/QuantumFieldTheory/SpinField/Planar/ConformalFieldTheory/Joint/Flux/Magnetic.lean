module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Pure

/-! # The local law of magnetic words

A word of spins together with one stress tensor is read from the stress
kernel. Its local Ward action is the conformal variation of the spins.
A spacetime rotation does not change a spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling QFTInfra.CFT QFTInfra.Foundation
open QFTInfra.Field.CorrelationFunction
open Stress (IsConformalStressTensor)
open Stress.WardFlux.Single (localCharge localAction)
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}
  {Δ Bj Bt : ℝ} {n : ℕ} {x : Config 2 n}

theorem spin_word (hG : IsSplit Δ Bj Bt P Q G)
    (hK : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      Q n (.inl ∘ l) x = K n l x)
    (m : Fin n → Fin 2) (hx : Function.Injective x) :
    G n (fun i => spin (m i)) x = K n m x :=
  (hG.tensors n (.inl ∘ m) x hx).trans (hK n m x hx)

theorem tensor_word (hG : IsSplit Δ Bj Bt P Q G) (m : Fin n → Fin 2) (A : Frame 2)
    {y : Point 2} (hy : Function.Injective (Fin.cons y x)) :
    G (n+1) (Fin.cons (.inr A) fun i => spin (m i)) (Fin.cons y x) =
      Q (n+1) (Fin.cons (.inr A) (.inl ∘ m)) (Fin.cons y x) := by
  rw [← hG.tensors _ _ _ hy]
  refine congrFun (congrArg (G (n+1)) ?_) _
  funext i
  cases i using Fin.cases <;> rfl

/-- The derivative in one position is a derivative of the whole word. -/
theorem position_derivative {F : Config 2 n → ℝ} (hF : DifferentiableAt ℝ F x) (i : Fin n)
    (v : Point 2) :
    fderiv ℝ (fun p => F (Function.update x i p)) (x i) v = fderiv ℝ F x (Pi.single i v) := by
  have hu := hasFDerivAt_update (𝕜 := ℝ) x (i := i) (x i)
  have hf : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  have hc : HasFDerivAt (fun p => F (Function.update x i p)) _ (x i) := hf.comp (x i) hu
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem spin_response (hG : IsSplit Δ Bj Bt P Q G)
    (hK : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      Q n (.inl ∘ l) x = K n l x)
    (m : Fin n → Fin 2) (hx : Function.Injective x) (g : Generator 2) (i : Fin n) :
    response G Δ g (fun i => spin (m i)) x i = localAction Δ (K n m) x g.velocity i := by
  have ho := (UniqueCFT.isOpen_distinct_config n).mem_nhds (show Function.Injective x from hx)
  have he : G n (fun i => spin (m i)) =ᶠ[𝓝 x] K n m := by
    filter_upwards [ho] with z hz
    exact spin_word hG hK m hz
  have hd : DifferentiableAt ℝ (G n fun i => spin (m i)) x :=
    ((hG.smooth n _).contDiffAt ho).differentiableAt (by simp)
  have hz : G n (Function.update (fun i => spin (m i)) i
      (CurrentStressKernel.rotate (g.rotation (x i)) (spin (m i)))) x = 0 :=
    (hG.spinLinear n (fun i => spin (m i)) x hx i).map_zero
  have hw : CurrentStressKernel.dimension (fun _ => Δ) (spin (m i)) = Δ := rfl
  rw [response, position_derivative hd, hz, hw, he.fderiv_eq, he.eq_of_nhds, localAction,
    velocity_trace]
  ring

/-- The stress tensor acts on every magnetic word by the conformal variation. -/
theorem magnetic_law {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {T : Stress.Insertion}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hQ : IsConformalStressTensor μ K Δ Bt Q T) (hG : IsSplit Δ Bj Bt P Q G) :
    ∀ n (m : Fin n → Fin 2), LocalLaw G Δ fun i => spin (m i) := by
  intro n m x hx g f c hf hc he
  have hl : Stress.WardFlux.Single.LocalLaw Q K Δ :=
    Stress.Fixed.Gap.Tower.Charge.Magnetic.localLaw_of_mixed hν hS h hQ.magnetization
      hQ.conformal hQ.splitting hQ.threePoint
  have hn : ∀ᵐ y : Point 2, ∀ i, y ≠ x i := ae_all_iff.mpr fun i => volume.ae_ne _
  have hq : charge G g (fun i => spin (m i)) x f = localCharge Q m x g.velocity f := by
    refine integral_congr_ae ?_
    filter_upwards [hn] with y hy
    have hi : Function.Injective (Fin.cons y x) :=
      Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => hy i hi.symm, hx⟩
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Stress.WardFlux.Single.current, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [CurrentStressKernel.tensor, tensor_word hG m _ hi, Stress.WardFlux.entry]
    ring
  rw [hq, hl m hx (velocity_smooth g) (velocity_killing g) hf hc he]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (c i * ·) (spin_response hG hQ.magnetization m hx g i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
