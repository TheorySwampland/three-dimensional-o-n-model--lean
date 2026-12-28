module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Move the shell detection theorem to the transverse direction of
the thermal unit. The normal is the second lattice axis throughout,
including in the distant heat-bond pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical Filter MeasureTheory NonGaussian Stress.Fixed
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {n r : ℕ → ℕ} {X : ℕ → Observable}

def reflection (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : Observable) (h : ℕ) : ℝ :=
  Real.sqrt (∫ σ, F σ * F (σ ∘ axisReflection 1 (2 * h)) ∂ν.toMeasure)

private def swap : Site → Site :=
  signedPermutation (Equiv.swap 1 2) (Stress.direction ∘ fun _ => true)

private def turn (F : Observable) : Observable := fun σ => F (σ ∘ swap)

private theorem flip (k : ℤ) (σ : SpinConfiguration 2) :
    (σ ∘ axisReflection 2 k) ∘ swap = (σ ∘ swap) ∘ axisReflection 1 k := by
  funext x
  apply congrArg σ
  funext i
  fin_cases i <;> simp [swap,signedPermutation,Stress.direction,axisReflection,Equiv.swap_apply_def]

private theorem turn_reflection (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsBoundedObservable F) (h : ℕ) :
    Shell.mirror ν (turn F) h = reflection ν F h := by
  have he := integral_signedPermutation (NonGaussian.Threshold.reflected hν).1.cubic
    (Equiv.swap 1 2) (fun _ => true) (hF.mul (hF.reindex (axisReflection 1 (2*h)))).1
  rw [Shell.mirror,reflection]
  simp only [turn,flip]
  exact congrArg Real.sqrt he

private theorem turn_prediction (F : Observable) (h : ℕ) :
    prediction (turn F) h = prediction F h :=
  prediction_signedPermutation F h (Equiv.swap 1 2) (fun _ => true)

theorem bound_reflection (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ j ≥ 2, ∀ F : Observable, IsBoundedObservable F →
      DependsOn F (box j : Set Site) → ∀ m, 8*j < m →
        reflection ν F m ≤ C * prediction F j := by
  obtain ⟨C,hC,hc⟩ := Construction.WallGate.cost_inner ht
  refine ⟨C,hC,?_⟩
  intro j hj G hg hd m hm
  rw [← turn_reflection hν hg,← turn_prediction G]
  exact Shell.mirror_le_prediction_bounded hν (by omega) hC (hc j hj)
    (hg.reindex _) (fun _ _ he => hd fun _ hx => he _
      (signedPermutation_mem_box (Equiv.swap 1 2) (fun _ => true) hx)) hm

theorem detects (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop)
    (hb : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box (r i) : Set Site))
    (hr : ∀ k : ℕ, ∀ᶠ i in atTop, k * r i ≤ n i)
    (hw : ∀ u : ℝ, 0 < u → u < 1 → ∃ C : ℝ, ∀ᶠ i in atTop,
      prediction (X i) ⌊u * n i⌋₊ ≤ C)
    (hz : ∀ u : ℝ, 0 < u → u < 1 →
      Tendsto (fun i => reflection ν (X i) ⌊u * n i⌋₊) atTop (𝓝 0)) :
    Tendsto (fun i => prediction (X i) (n i)) atTop (𝓝 0) := by
  have hv : ∀ i, DependsOn (turn (X i)) (box (r i) : Set Site) := by
    intro i σ τ h
    exact hs i fun x hx => h _ (signedPermutation_mem_box (Equiv.swap 1 2)
      (fun _ => true) hx)
  have hh := Shell.detects hν ht n r (fun i => turn (X i)) hn
    (fun i => (hb i).reindex _) hv hr
    (fun u hu hu' => by simpa only [turn_prediction] using hw u hu hu')
    (fun u hu hu' => by simpa only [fun i => turn_reflection hν (hb i)] using hz u hu hu')
  simpa only [turn_prediction] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
