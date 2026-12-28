module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Determinant

/-! Uniform exterior-power estimate in the heated finite volumes.
The common constant is chosen before the row temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Wall
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {β C : ℝ}

def Bound (β C : ℝ) : Prop :=
  ∀ p n k : ℕ, 1 ≤ p → ∀ Ω : Finset Site, box (96*s p n) ⊆ Ω →
    ∀ F G : Fin k → Observable, (∀ i, Continuous (F i)) → (∀ j, Continuous (G j)) →
      (∀ i, DependsOn (F i) (box (2*p) : Set Site)) →
      (∀ j, DependsOn (G j) (box (96*s p n) : Set Site)ᶜ) →
      |(Matrix.of fun i j =>
        ∫ σ, F i σ * G j σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure).det| ≤
        C^k * (∏ i, moment β (box (8*p)) (F i)) *
          (∏ j, moment β (Ω \ box (32*s p n)) (G j)) * (C^k / Real.sqrt k.factorial)^n

theorem Budget.continuousEstimate (h : Budget β C) (hC : 1 ≤ C) :
    Bound β (Real.exp 1 * (C^2)^3) := by
  intro p n k hp Ω hΩ F G hf hg hF hG
  let o : ↥Ω := ⟨0,hΩ (origin_mem _)⟩
  let F' (i : Fin k) := entry β o p (sample Ω (F i))
  let G' (i : Fin k) := exit β o p n (sample Ω (G i))
  have hf' (i : Fin k) : Continuous (F' i) :=
    endpoint_continuous (good_induced β o _) _ (outside_good β o _) (continuous_sample (hf i))
  have hg' (j : Fin k) : Continuous (G' j) :=
    endpoint_continuous (good_induced β o _) _ (inside_good β o _) (continuous_sample (hg j))
  have hc : C ≤ C^2 := by nlinarith
  have hentry (i : Fin k) (x : ↥Ω → Circle) :
      |F' i x| ≤ C^2 * moment β (box (8*p)) (F i) :=
    (h.entry_le o hp (fits_zero hΩ (by omega)) (hf i) (hF i) x).trans
      (mul_le_mul_of_nonneg_right hc (moment_nonneg β _ _))
  have hexit (j : Fin k) (x : ↥Ω → Circle) :
      |G' j x| ≤ C^2 * moment β (Ω \ box (32*s p n)) (G j) :=
    (h.exit_le o hp hΩ (hg j) (hG j) x).trans
      (mul_le_mul_of_nonneg_right hc (moment_nonneg β _ _))

  have he (i j : Fin k) :
      Determinant.pair (XY.product ↥Ω) (density β o p) (kernel β o p) (F' i) (G' j) n =
        ∫ σ, F i σ * G j σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure :=
    chain_sample β o hp hΩ (hf i) (hg j) (hF i) (hG j)
  have hu := Determinant.det_pair_le_scaled (n := n) (p := density β o p) (K := kernel β o p)
    (ν := XY.product ↥Ω) (hC.trans hc)
    (fun i _ => (good_density β o p i).cont) (fun i _ x => ((good_density β o p i).pos x).le)
    (fun _ hi => (h.integral_density o hp hΩ hi).trans hc)
    (fun i _ => continuous_kernel β o p i)
    (fun _ hi => h.kernel_bound (zero_le_one.trans hC) o hp hΩ hi) hf' hg'
    (fun i => moment_nonneg β (box (8*p)) (F i))
    (fun j => moment_nonneg β (Ω \ box (32*s p n)) (G j)) hentry hexit
  simp only [he] at hu
  exact hu

theorem uniform (ht : Current.BoundedTwist) :
    ∃ C ≥ (1:ℝ), ∀ β, 0 ≤ β → β ≤ betaChi → Bound β C := by
  obtain ⟨C,hC,h⟩ := budget ht
  exact ⟨_,one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr zero_le_one)
    (one_le_pow₀ (one_le_pow₀ hC)),fun β hβ hb => (h β hβ hb).continuousEstimate hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
