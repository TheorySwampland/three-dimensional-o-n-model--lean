module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Apply the true jump estimate to measurable local letter kernels via a single Gibbs update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical

open Finset MeasureTheory NonGaussian Critical Stress.Fixed
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Chain.Scale.Report.Gain.Joining.Translation (jump_exterior)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {r s b j L : ℕ} {u v : Site}

theorem measurable_jump (hν : IsFreeBoundaryState betaChi ν) (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ ∀ r s R L : ℕ,
      r+1+b*s ≤ R → 2*(K*R) ≤ L → ∀ u ∈ box s,
      ∀ X Y : Observable, ∀ M : ℝ, Measurable X →
      DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
      Measurable Y → DependsOn Y (box (L-1) : Set Site)ᶜ → (∀ σ, |Y σ| ≤ M) →
      |∫ σ, jump u b X σ * Y σ ∂ν.toMeasure| ≤ D * ((R:ℝ)/L)^b * M := by
  obtain ⟨K,hK,D,hD,hd⟩ := jump_exterior hν Current.bounded_twist b
  refine ⟨K,hK,D,hD,?_⟩
  intro r s R L hr hl u hu X Y M hx hx' hx₁ hy hy' hy₁
  have hX : IsBoundedObservable X := ⟨hx,1,hx₁⟩
  have hY : IsBoundedObservable Y := ⟨hy,M,hy₁⟩
  have h₁ : R ≤ K*R := Nat.le_mul_of_pos_left _ hK
  have he := exchange_jump (r := r) (b := b) hν hX hY hy' hu
    (show (0:Site) ∈ box 0 by simp [mem_box_norm]) (by omega)
  have hz (σ : SpinConfiguration 2) : StatisticalMechanics.shift 0 σ = σ := by
    funext i
    simp [StatisticalMechanics.shift]
  simp only [hz] at he
  rw [← he]
  refine hd (r+1) s R L (by omega) hr hl u hu _ _ _ (continuous_gibbsAverage hX hx') ?_ ?_ hy hy' hy₁
  · exact (gibbsAverage_dependsOn hx hx' (box r)).mono
      (Finset.coe_subset.mpr (sdiff_subset.trans (union_subset
        (Cut.box_subset (Nat.le_succ r)) (Activation.neighborhood_box _))))
  intro σ
  simpa only [gibbsAverage,probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := X) (μ := (updateLaw betaChi (box r) σ).toMeasure)
      (C := 1) (Filter.Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (hx₁ τ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical
end
