module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Nonzero

/-!
# A positive wall prediction for every fine mesh

Fix the magnetic translation test once. Its positive limit forces at
least one cubic projection to have a positive prediction at each fine
mesh. The same projection works at all intermediate walls containing
its support. The lower bound and the physical radius can be chosen
before the microscopic tensor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open NonGaussian Response QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace CellResponse

/-- The physical wall radius is common to all the microscopic tensors
realizing the given magnetic variation. -/
theorem prediction_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ ∀ Q, CellResponse ν z Q →
      ∀ᶠ n : ℕ in atTop, ∃ p, ε ≤ prediction (projection Q p n) ⌊ρ * n⌋₊ := by
  obtain ⟨u,_,hu⟩ := magnetic_detector h.normalized (one_half_pos.trans h.lower)
  obtain ⟨d⟩ := Cell.exists_buffer u
  have hb := threeBox hν (wall_of_twist hν ht) (spin_of_twist hν hS h ht)
  obtain ⟨ρ,C,hρ,hC,hb⟩ := d.threeBox_bound hν hb
  let b := magneticReading μ u / 2
  have hpos : 0 < b := half_pos hu
  refine ⟨ρ,(b/2)/C,hρ,by positivity,?_⟩
  intro Q hq
  have hl := d.tendsto_latticeReading_magnetic hq.ward hν hS h.convergence
    (spinKernelLimit_of_conformal hν hS h 2) hq.symmetry (fun p => (hq.estimate p).integrable)
  filter_upwards [hb, hl.eventually_const_lt (half_lt_self hu),
    (hq.estimate .diagonal).integrable, (hq.estimate .shear).integrable,
    (hq.estimate .diagonal).support ρ hρ, (hq.estimate .shear).support ρ hρ]
    with n hn hv hd hf hds hfs
  by_contra! he
  have h₁ := (le_abs_self _).trans (hn _ _ hd hds)
  have h₂ := (le_abs_self _).trans (hn _ _ hf hfs)
  have hd' := h₁.trans_lt ((lt_div_iff₀' hC).mp (he .diagonal))
  have hf' := h₂.trans_lt ((lt_div_iff₀' hC).mp (he .shear))
  exact (not_lt_of_ge (add_lt_add hd' hf').le) (by rw [add_halves]; exact hv)

private theorem compare_walls (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℕ, ∀ r ≥ R, ∀ p X, IntegrableProbe p X →
      DependsOn X (box r : Set Site) → ∀ k, r ≤ k → prediction X k ≤ C * prediction X r := by
  obtain ⟨D,hD,hd⟩ := ((predictionComparison ht).admissible .diagonal).extend
  obtain ⟨F,hF,hf⟩ := ((predictionComparison ht).admissible .shear).extend
  obtain ⟨R,hr⟩ := eventually_atTop.mp (hd.and hf)
  refine ⟨D + F,by positivity,R,?_⟩
  intro r hR p X hX hs k hk
  cases p with
  | diagonal =>
    exact ((hr r hR).1 X hX hs k hk).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le) (prediction_nonneg _ _))
  | shear =>
    exact ((hr r hR).2 X hX hs k hk).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (prediction_nonneg _ _))

/-- The choice of component may vary with the mesh, but is fixed
throughout the range of walls. The free prediction of the unscaled
projection is the cubic prediction of its response template. -/
theorem uniform_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ (ρ ε : ℝ) (R : ℕ), 0 < ρ ∧ 0 < ε ∧ ∀ Q, CellResponse ν z Q →
      ∀ᶠ n : ℕ in atTop, ∃ p, ∀ r ≥ R, r ≤ ⌊ρ * n⌋₊ →
        DependsOn (projection Q p n) (box r : Set Site) →
        ε ≤ (n : ℝ) ^ 3 * prediction (responseTemplate (projection Q p) n) r := by
  obtain ⟨ρ,b,hρ,hb,hd⟩ := prediction_lower hν hS h ht
  obtain ⟨C,hC,R,hc⟩ := compare_walls ht
  refine ⟨ρ,b/C,R,hρ,by positivity,?_⟩
  intro Q hq
  filter_upwards [hd Q hq, (hq.estimate .diagonal).integrable,
    (hq.estimate .shear).integrable, eventually_gt_atTop 0] with n hn hd hf hn'
  obtain ⟨p,hp⟩ := hn
  have hi : IntegrableProbe p (projection Q p n) := by
    cases p
    · exact hd
    · exact hf
  refine ⟨p,fun r hr hk hs => ?_⟩
  rw [responseTemplate_prediction _ hn', div_le_iff₀' hC]
  exact hp.trans (hc r hr p _ hi hs _ hk)

end CellResponse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
