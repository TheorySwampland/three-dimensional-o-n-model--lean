module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Dual

/-! An actual positive finite-rank kernel between a past and a future
observation gives the full plane matrix, with no vacuum restriction
on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

variable {T : Square.Map h} {K : Kernel (Patch h)}

theorem reverse_read (hh : 1 ≤ h) (hK : FiniteRank K) (hT : Implements K T)
    (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    project0 (read h (transpose K) * Y) =
      adjoint ((extension hh).act T) (project0 Y) := by
  obtain ⟨s,f,g,he⟩ := hK
  have hr : read h (transpose K) = ∑ i, element (f i) (g i) := by
    refine ContinuousMap.ext fun σ => ?_
    rw [ContinuousMap.sum_apply]
    exact Rank.inserted he σ
  change _ = (slot true (project0 Y)) ((extension hh).linear T)
  rw [hr,Rank.operator he hT,Finset.sum_mul,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => rank_one hh _ _ hy

theorem read_after (hh : 1 ≤ h) (hK : FiniteRank K) (hT : Implements K T)
    (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    project0 (read h K * Y) = (extension hh).act T (project0 Y) := by
  have ht := reverse_read hh hK.transpose hT.transpose hy
  rw [(extension hh).dual,ContinuousLinearMap.adjoint_adjoint] at ht
  exact ht

theorem slit (hh : 1 ≤ h) (hK : FiniteRank K) (hT : Implements K T)
    (hx : DependsOn X (Stiffness.Markov.lower 2 0)) (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    (∫ σ, X σ * read h K σ * Y σ ∂vacuum) =
      ⟪project0 X,(extension hh).act T (project0 Y)⟫_ℝ := by
  have h₁ : DependsOn (reverse (read h K * Y)) (Stiffness.Markov.lower 2 0) :=
    fun _ _ e => congrArg₂ (· * ·) (Opposite.before K e) (before_zero hy e)
  have h₂ : DependsOn (reverse (reverse X)) (Stiffness.Markov.lower 2 0) := by rwa [reverse_twice]
  rw [← read_after hh hK hT hy,← project_reverse X,real_inner_comm,folded h₁ h₂,reverse_twice]
  exact integral_congr_ae (.of_forall fun σ => by dsimp only; rw [ContinuousMap.mul_apply,mul_assoc,mul_comm (X σ)])

theorem slit_transpose (hh : 1 ≤ h) (hK : FiniteRank K) (hT : Implements K T)
    (hx : DependsOn X (Stiffness.Markov.lower 2 0)) (hy : DependsOn Y (Stiffness.Markov.upper 2 1)) :
    (∫ σ, X σ * read h (transpose K) σ * Y σ ∂vacuum) =
      ⟪(extension hh).act T (project0 X),project0 Y⟫_ℝ := by
  rw [slit hh hK.transpose hT.transpose hx hy,← (extension hh).dual,
    ContinuousLinearMap.adjoint_inner_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
