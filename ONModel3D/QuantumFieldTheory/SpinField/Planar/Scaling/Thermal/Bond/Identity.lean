module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Projection
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure

/-! Two exact identities for the full Gibbs law. A separated pair may
be read on two walls, and a nested pair at one center reads the squared
norm of the more distant projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {ν : State} {r s : ℝ} {n : ℕ}

theorem exterior_pair (hν : IsFreeBoundaryState betaChi ν) (A : Finset Site)
    (F G : C(SpinConfiguration 2,ℝ)) (hG : ∀ σ η, G (fillRegion A σ η) = G σ) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) =
      ∫ σ, resample betaChi A F σ * G σ ∂ν.toMeasure := by
  have hg := (NonGaussian.Threshold.state_of_free hν).gibbs
  simpa only [ContinuousMap.mul_apply, ExternalField.resample_mul_exterior betaChi A F G hG]
    using Stiffness.Window.integral_resample hg A (F*G)

theorem heatCov_eq_inner (hν : IsFreeBoundaryState betaChi ν) (hr : 1 < r)
    (hn : 2*r + 3 < (n : ℝ)) :
    Unit.heatCov ν n = ⟪P ν r 0, P ν r (endSite n)⟫_ℝ := by
  let z := endSite n
  have hd := Finset.disjoint_left.mp (disjoint_end (zero_lt_one.trans hr) hn)
  have h₁ (σ : SpinConfiguration 2) (η : Pattern 2 (ball r)) :
      Unit.U ν z (fillRegion (ball r) σ η) = Unit.U ν z σ := by
    refine edge_depends ν z fun x hx => ?_
    exact dite_eq_right (fun h => hd (subset_neighborhood _ h) (edge_subset hr z hx))
  have h₂ (σ : SpinConfiguration 2) (η : Pattern 2 (move z (ball r))) :
      wall ν r 0 (fillRegion (move z (ball r)) σ η) = wall ν r 0 σ := by
    have h := wall_depends ν hr 0
    rw [move_zero] at h
    refine h fun x hx => ?_
    exact dite_eq_right (hd (Finset.mem_sdiff.mp hx).1)
  rw [Unit.heatCov_eq, real_inner_comm, inner_P]
  change (∫ σ, Unit.U ν 0 σ * Unit.U ν z σ ∂ν.toMeasure) =
    ∫ σ, wall ν r z σ * wall ν r 0 σ ∂ν.toMeasure
  rw [exterior_pair hν _ _ _ h₁]
  simp_rw [← wall_origin, mul_comm (wall ν r 0 _)]
  exact exterior_pair hν _ (Unit.U ν z) _ h₂

theorem p_le_D (hν : IsFreeBoundaryState betaChi ν) (hr : 1 < r)
    (hn : 2*r + 3 < (n : ℝ)) : Unit.p ν n ≤ D ν r := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Unit.p_sq hν, heatCov_eq_inner hν hr hn]
  exact (real_inner_le_norm _ _).trans_eq (by rw [norm_P hν, norm_P hν, sq])

theorem wall_fill_of_subset {A B : Finset Site} (h : A ⊆ B)
    (F : C(SpinConfiguration 2,ℝ)) (σ : SpinConfiguration 2) (η : Pattern 2 A) :
    resample betaChi B F (fillRegion A σ η) = resample betaChi B F σ := by
  let ξ : Pattern 2 B := fun j => fillRegion A σ η j.val
  have he : fillRegion B σ ξ = fillRegion A σ η := by
    funext x
    by_cases hx : x ∈ B
    · exact dite_eq_left hx
    · simp [fillRegion, hx, show x ∉ A from fun ha => hx (h ha)]
  exact he ▸ resample_fill betaChi B F σ ξ

theorem inner_nested (hν : IsFreeBoundaryState betaChi ν) (hrs : r ≤ s) :
    ⟪P ν r 0, P ν s 0⟫_ℝ = D ν s ^ 2 := by
  have he := exterior_pair hν (ball r) (Unit.U ν 0) (wall ν s 0) (by
    simp only [wall_origin]
    exact wall_fill_of_subset (ball_mono hrs) _)
  rw [inner_P, D_sq]
  simp only [wall_origin] at he ⊢
  rw [← he]
  exact Stiffness.Window.integral_mul_resample (NonGaussian.Threshold.state_of_free hν).gibbs _ _

theorem D_antitone (hν : IsFreeBoundaryState betaChi ν) : Antitone (D ν) := by
  intro r s hrs
  have h := real_inner_le_norm (P ν r 0) (P ν s 0)
  rw [inner_nested hν hrs, norm_P hν, norm_P hν, sq] at h
  rcases (show 0 ≤ D ν s from norm_nonneg _).eq_or_lt with he | hp
  · rw [← he]; exact norm_nonneg _
  exact le_of_mul_le_mul_right h hp

theorem D_pos (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) : 0 < D ν r := by
  let s := max 2 r
  have hs : 1 < s := one_lt_two.trans_le (le_max_left _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*s + 3)
  exact ((Unit.p_pos hν n).trans_le (p_le_D hν hs hn)).trans_le
    (D_antitone hν (le_max_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
