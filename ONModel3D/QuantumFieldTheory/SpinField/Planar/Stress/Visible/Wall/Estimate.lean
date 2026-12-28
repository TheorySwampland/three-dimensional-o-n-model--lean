module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Determinant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation

/-! # Exterior powers of the weighted wall transfers in the original lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

/-- All transfer norms are bounded by the same cost. The endpoint
averages occur once, independently of the number of intervening walls. -/
theorem Budget.continuousEstimate (h : Budget C) (hC : 1 ≤ C) :
    ContinuousEstimate (Real.exp 1 * (C^2)^3) := by
  intro p n k hp Ω hΩ F G hf hg hF hG
  let o : ↥Ω := ⟨0,hΩ (origin_mem _)⟩
  let F' (i : Fin k) := entry o p (sample Ω (F i))
  let G' (i : Fin k) := exit o p n (sample Ω (G i))
  have hf' (i : Fin k) : Continuous (F' i) :=
    endpoint_continuous (good_induced o _) _ (outside_good o _) (continuous_sample (hf i))
  have hg' (j : Fin k) : Continuous (G' j) :=
    endpoint_continuous (good_induced o _) _ (inside_good o _) (continuous_sample (hg j))
  have hc : C ≤ C^2 := by nlinarith
  have hentry (i : Fin k) (x : ↥Ω → Circle) :
      |F' i x| ≤ C^2 * moment (box (8*p)) (F i) :=
    (h.entry_le o hp (fits_zero hΩ (by omega)) (hf i) (hF i) x).trans
      (mul_le_mul_of_nonneg_right hc (moment_nonneg _ _))
  have hexit (j : Fin k) (x : ↥Ω → Circle) :
      |G' j x| ≤ C^2 * moment (Ω \ box (32*s p n)) (G j) :=
    (h.exit_le o hp hΩ (hg j) (hG j) x).trans
      (mul_le_mul_of_nonneg_right hc (moment_nonneg _ _))

  have he (i j : Fin k) :
      Determinant.pair (XY.product ↥Ω) (density o p) (kernel o p) (F' i) (G' j) n =
        ∫ σ, F i σ * G j σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure :=
    chain_sample o hp hΩ (hf i) (hg j) (hF i) (hG j)
  have hu := Determinant.det_pair_le_scaled (n := n) (p := density o p) (K := kernel o p)
    (ν := XY.product ↥Ω) (hC.trans hc)
    (fun i _ => (good_density o p i).cont) (fun i _ x => ((good_density o p i).pos x).le)
    (fun _ hi => (h.integral_density o hp hΩ hi).trans hc)
    (fun i _ => continuous_kernel o p i)
    (fun _ hi => h.kernel_bound (zero_le_one.trans hC) o hp hΩ hi) hf' hg'
    (fun i => moment_nonneg (box (8*p)) (F i))
    (fun j => moment_nonneg (Ω \ box (32*s p n)) (G j)) hentry hexit
  simp only [he] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
