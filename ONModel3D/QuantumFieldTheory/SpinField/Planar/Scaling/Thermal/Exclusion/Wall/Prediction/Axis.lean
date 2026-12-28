module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! It suffices to approximate the normalized bond on the first lattice
axis. Cubic symmetry preserves the critical centering and the free
prediction seminorm, including the sign of the thermal perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (prediction prediction_signedPermutation prediction_smul
  signedPermutation_mem_box integral_signedPermutation)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {ι : Type*} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {n : ι → ℕ}

/-- The centered first-axis heat bond in thermal units. -/
def normalized (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (σ : SpinConfiguration 2) :
    ℝ := Unit.U ν 0 σ / Unit.p ν n

def Axis (l : Filter ι) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ι → ℕ) : Prop :=
  ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ᶠ i in l,
    Approx (normalized ν (n i)) ⌊ρ * (n i : ℝ)⌋₊ η D

private def swap (j : Fin 3) :=
  signedPermutation (Equiv.swap j 0) (Stress.direction ∘ fun _ => true)

private theorem rotated (j : Fin 3) (σ : SpinConfiguration 2) :
    bondValue 2 (0,0) (σ ∘ swap j) = bondValue 2 (0,j) σ := by
  have h₀ : swap j 0 = 0 := by ext; simp [swap, signedPermutation]
  have h₁ : swap j (Pi.single 0 1) = Pi.single j 1 := by
    funext i
    by_cases h : i = j
    · subst i
      simp [swap, signedPermutation, Stress.direction]
    · have ht : Equiv.swap j 0 i ≠ 0 :=
        fun he => h ((Equiv.swap j 0).injective (he.trans (Equiv.swap_apply_left j 0).symm))
      simp [swap, signedPermutation, h, ht]
  simp only [bondValue_apply, Function.comp_apply, h₀, target, zero_add, h₁]

private theorem rotated_mean (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) :
    readings ν (bondValue 2 (0,j)) = readings ν (bondValue 2 (0,0)) := by
  have h := integral_signedPermutation (NonGaussian.Threshold.reflected hν).1.cubic (Equiv.swap j 0)
    (fun _ => true) (bondValue 2 (0,0)).continuous.measurable
  exact (integral_congr_ae (.of_forall fun σ => (rotated j σ).symm)).trans h

private theorem rotated_bond (hν : IsFreeBoundaryState betaChi ν) {N : ℕ} (hn : 0 < N)
    (j : Fin 3) (σ : SpinConfiguration 2) :
    bond (Unit.T ν) N j σ = -normalized ν N (σ ∘ swap j) := by
  have hx : (0,j) ∈ incidentBonds (box (1*N)) :=
    mem_incident.mpr (.inl (Critical.mem_box_norm.mpr (by simp)))
  have he := free_unique hν (XY.freeState_free NonGaussian.Threshold.betaChi_pos.le)
  subst ν
  rw [bond, Thermal.Dose.Forest.thermal, ite_eq_left hx, rotated_mean hν j]
  simp only [normalized, Unit.U, ContinuousMap.sub_apply, ContinuousMap.const_apply,
    rotated, Unit.T]
  rw [← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity : (N : ℝ)^3 ≠ 0)]
  ring

theorem Axis.one (h : Axis l ν n) (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n l atTop) : One l (Unit.T ν) n := by
  intro ρ hρ η hη
  obtain ⟨D,hD,hd⟩ := h ρ hρ η hη
  refine ⟨D,hD,?_⟩
  filter_upwards [hd, hn.eventually (eventually_gt_atTop 0)] with i hi hi' j
  obtain ⟨G,hg,hs,hb,he⟩ := hi
  let Y : Probe := fun σ => -G (σ ∘ swap j)
  have hm : Measurable (fun σ : SpinConfiguration 2 => σ ∘ swap j) :=
    Measurable.of_eval fun x => measurable_pi_apply _
  refine ⟨Y,(hg.comp hm).neg,?_,?_,?_⟩
  · intro σ τ hστ
    exact congrArg Neg.neg (hs fun x hx => hστ _
      (signedPermutation_mem_box (Equiv.swap j 0) (fun _ => true) hx))
  · exact fun σ => (abs_neg _).trans_le (hb _)
  · have hh : bond (Unit.T ν) (n i) j - Y =
        (-1 : ℝ) • (fun σ => (normalized ν (n i) - G) (σ ∘ swap j)) := by
      funext σ
      simp only [Pi.sub_apply, Y, Pi.smul_apply, smul_eq_mul, rotated_bond hν hi']
      ring
    rw [hh, prediction_smul, abs_neg, abs_one, one_mul]
    exact (prediction_signedPermutation (normalized ν (n i) - G) _ (Equiv.swap j 0)
      (fun _ => true)).trans_le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
