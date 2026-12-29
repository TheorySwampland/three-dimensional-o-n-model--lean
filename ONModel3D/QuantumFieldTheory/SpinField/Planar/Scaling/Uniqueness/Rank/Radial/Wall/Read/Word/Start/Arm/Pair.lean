module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Separate

/-! Two separate internal Gibbs updates bound each spin pair by a product of arms.
Centering costs one further copy of the uniform conditional estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical MeasureTheory Filter NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Rigid (Measured)
open NonGaussian.Threshold (twoPoint_nonneg twoPoint_neg)
open Stress.Fixed.Shell
open Critical.Interaction
open Thermal.Infrared.Correlation (bump_range)
open Thermal.Dose (arm arm_translate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open QFTInfra.Foundation
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.Germ
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {s : ℕ}

open Stress.Fixed (gibbsAverage)
open Thermal.Bond.Single.Outer (seed seed_windows)
open StatisticalMechanics.PhaseDiagram (continuous_spin)

private theorem updated_link (hs : 0 < s) (hs' : 4096 ≤ s)
    {p : Site × Site} (hp : p ∈ supportPair (reciprocal s hs) seed_windows.inner.admissible)
    (σ : SpinConfiguration 2) :
    |resample betaChi (box (s/4)) (link p.1 p.2) σ| ≤
      2 * arm betaChi (box (s/4096-1)) 0 ^ 2 := by
  obtain ⟨hx,hy,hd⟩ := patch_geometry hs hs' hp
  let μ := (updateLaw betaChi (box (s/4)) σ).toMeasure
  let G (i : Fin 2) (τ : SpinConfiguration 2) : ℝ := (τ p.1).val i * (τ p.2).val i
  have hG (i) : Integrable (G i) μ := by
    have hc : Continuous (G i) := by
      unfold G
      fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (τ) : link p.1 p.2 τ = ∑ i, G i τ := by
    rw [link_read,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [← integral_updateLaw]
  change |∫ τ, link p.1 p.2 τ ∂μ| ≤ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hG i)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin 2, arm betaChi (box (s/4096-1)) 0 ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := Arm.two hx hy hd (Arm.center _ _) (Arm.center _ _) i i σ
      rw [patch,patch,arm_translate,arm_translate] at h
      rw [sq]
      exact h
    _ = _ := by simp

private theorem sample_cap (hS : IsRawField S) (z : Spacing → Spacing)
    (hs : 0 < s) (hs' : 4096 ≤ s) (σ : SpinConfiguration 2) :
    |resample betaChi (box (s/4)) (Thermal.Infrared.sample hS z (reciprocal s hs) seed) σ| ≤
      budget z (reciprocal s hs) seed_windows.inner.admissible *
        (2 * arm betaChi (box (s/4096-1)) 0 ^ 2) := by
  let a := reciprocal s hs
  let μ := (updateLaw betaChi (box (s/4)) σ).toMeasure
  rw [sample_spread hS z _ seed_windows.inner.admissible,← integral_updateLaw]
  simp only [spread,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ => ((link i.1 i.2).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _) : Integrable _ μ).const_mul _)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [budget,Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [integral_const_mul,abs_mul,abs_of_nonneg (price_nonneg z a seed_windows.inner.admissible p),
    integral_updateLaw]
  exact mul_le_mul_of_nonneg_left (updated_link hs hs' hp σ)
    (price_nonneg z a seed_windows.inner.admissible p)

theorem raw_cap (hS : IsRawField S) (ν : Thermal.Bond.State) (f : RealTest)
    (hs : 0 < s) (hs' : 4096 ≤ s)
    (hν : IsFreeBoundaryState betaChi ν) (σ : SpinConfiguration 2) :
    |bounded ν hS f hs σ| ≤ 2 * (budget (probeUnit ν S f) (reciprocal s hs)
      seed_windows.inner.admissible * (2 * arm betaChi (box (s/4096-1)) 0 ^ 2)) := by
  let X := Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal s hs) seed
  let μ := (updateLaw betaChi (box (s/4)) σ).toMeasure
  have hi : Integrable X μ := X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : bounded ν hS f hs σ = resample betaChi (box (s/4)) X σ - ∫ τ, X τ ∂ν.toMeasure := by
    change resample betaChi (box (s/4)) _ σ = _
    rw [← integral_updateLaw,← integral_updateLaw]
    simp only [raw,Thermal.Infrared.center,ContinuousMap.sub_apply,ContinuousMap.const_apply]
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  have hl := sample_cap hS (probeUnit ν S f) hs hs'
  rw [he,two_mul,Stiffness.Window.integral_resample
    (NonGaussian.Threshold.state_of_free hν).gibbs (box (s/4)) X]
  refine (abs_sub _ _).trans (add_le_add (hl σ) (abs_integral_le_integral_abs.trans ?_))
  have hc := continuous_resample betaChi (box (s/4)) X
  exact (integral_mono (hc.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _) hl).trans_eq (by rw [integral_const,probReal_univ,one_smul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
