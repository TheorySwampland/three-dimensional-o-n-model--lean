module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Bound

/-! Expand only crossing vacuum blocks. The source has no thermal
label and is never assigned to a vacuum block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open Finset Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table
open NonGaussian (betaChi)
open Thermal.Dose.Cumulant (block corrected continuous_corrected expand restrict choices
  leftover residual truncate)
open Thermal.Dose.Prediction (over_groups)
open Thermal.Dose.Forest (thermal)

variable {I : Type} [Fintype I] [DecidableEq I] {n J : ℕ} {T : ℕ → ℝ}
  {x : I → LatticeBond}

omit [Fintype I] in
theorem empty_word (σ : SpinConfiguration 2) :
    corrected (XY.freeState betaChi) T 1 n J x ∅ σ = 1 := by
  simp [corrected, Partition.wick, Partition.Series.mul_apply, Partition.power,
    Partition.expo_empty]

private theorem grouped (g : I → I) (σ : SpinConfiguration 2) :
    corrected (XY.freeState betaChi) T 1 n J x univ σ =
      ∑ q ∈ choices g (fun _ => True) J,
        (∏ P ∈ q.2.parts, -block (XY.freeState betaChi) T 1 n x P) *
        ∏ P ∈ leftover g q.1, corrected (XY.freeState betaChi) T 1 n J x P σ := by
  have he (Y : Partition.Series I ℝ) : restrict (fun _ => True) Y = Y := by
    ext P
    simp [Thermal.Dose.Cumulant.restrict, Partition.Series.cut]
  have h := expand (block (XY.freeState betaChi) T 1 n x)
    (fun i => thermal (XY.freeState betaChi) T 1 n (x i) σ) g (fun _ => True) J
  simp only [he] at h
  refine h.trans (sum_congr rfl fun q _ => congrArg (_ * ·) ?_)
  exact (over_groups g q.1 (fun P => corrected (XY.freeState betaChi) T 1 n J x P σ)
    (empty_word σ)).symm

theorem expansion (g : I → I) (X : Observable) :
    (∫ σ, corrected (XY.freeState betaChi) T 1 n J x univ σ * X σ ∂vacuum) =
      ∑ q ∈ choices g (fun _ => True) J,
        (∏ P ∈ q.2.parts, -block (XY.freeState betaChi) T 1 n x P) *
        part T n J X x g q.1 := by
  let c := fun q : Thermal.Dose.Cumulant.Choice I =>
    ∏ P ∈ q.2.parts, -block (XY.freeState betaChi) T 1 n x P
  have hi (q : Thermal.Dose.Cumulant.Choice I) :
      Integrable (fun σ => c q * (X σ * ∏ P ∈ leftover g q.1,
        corrected (XY.freeState betaChi) T 1 n J x P σ)) vacuum :=
    (continuous_const.mul (X.continuous.mul
      (continuous_finsetProd _ fun _ _ => continuous_corrected ..))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp_rw [part, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun q _ => hi q)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [grouped g, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by unfold c; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
