module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Goldstone
public import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Conditioning

/-! In a phase of maximal magnetization all second moments of the fluctuation
field converge along the real scales to one transverse Newton pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open Filter MeasureTheory QFTInfra.Foundation PhaseDiagram
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase
open Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem ergodic_of_phase (hβ : 0 < β) (hν : IsPhase β ν) : IsErgodicGibbsState β ν :=
  ergodic_of_pure hν.stationary (maximal_phase hβ hν.stationary hν.gibbs hν.length).1

/-- The internal projector perpendicular to the axis. -/
def projector (e : Spin N) (u v : SpinSpace N) : ℝ := ⟪u, v⟫_ℝ - ⟪u, e.val⟫_ℝ * ⟪e.val, v⟫_ℝ

theorem integral_transverseKernel (e : Spin N) (u v : SpinSpace N) (f g : RealTest) :
    (∫ p, transverseKernel e (directionTest u f) (directionTest v g) p) =
      projector e u v * newtonPair f g := by
  rw [newtonPair, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [transverseKernel, directionTest_apply, real_inner_smul_left, real_inner_smul_right,
    projector]
  ring

theorem exists_tendsto_moment (hβ : 0 < β) (hν : IsPhase β ν) (e : Spin N)
    (hm : 0 < spontaneousMagnetization N β)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) :
    ∃ A : ℝ, 0 < A ∧ spontaneousMagnetization N β ^ 2 ≤ β * A ∧ β * A ≤ 1 ∧
      ∀ (u v : SpinSpace N) (f g : RealTest), Tendsto (fun R : Scale => moment ν u v R f g) atTop
        (𝓝 (A * projector e u v * newtonPair f g)) := by
  obtain ⟨A, μ, F, hA, hl, hh, hF, hlim, hfree⟩ :=
    goldstone_limit N β hβ ν (ergodic_of_phase hβ hν) _ hm e he
  refine ⟨A, hA, hl, hh, fun u v f g => ?_⟩
  have hF' : F = fun R => fluctuation (magnetization ν) R := by
    funext R
    rw [he]
    exact fluctuation_unique (hF R)
  subst hF'
  have h := (hlim.2 2 ![directionTest u f, directionTest v g]).2.2
  simp only [mixedMoment_fluctuation] at h
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [(hfree.2 _ _).2, integral_transverseKernel, ← mul_assoc] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
