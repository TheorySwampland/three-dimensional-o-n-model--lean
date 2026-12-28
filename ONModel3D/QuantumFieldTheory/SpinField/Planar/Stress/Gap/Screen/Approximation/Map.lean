module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Second

/-! # Lattice transport preserves the second moment uniformly in the magnetic table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

open Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {f : ℕ → Site → Site} {w : ℕ → Site → ℝ} {A d r m : ℕ}
    {C δ ε : ℝ}

open Approximation

theorem map_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (t : Transport ν z n f w A) (d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ P : Poly (n k), P.Bound ν d C →
      |(∫ σ, |P.mapEval (f k) (w k) σ|^2 ∂ν.toMeasure) -
        (∫ σ, |P.eval σ|^2 ∂ν.toMeasure)| ≤ ε := by
  have hp := price_pos d hC
  have he := div_pos hε hp
  filter_upwards [map_moment hν hS h hn t (d+d) hC he] with k hk P hP
  exact (compare_square ν he P hP hk).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem map_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (t : Transport ν z n f w A) (d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ P : Poly (n k), P.Bound ν d C →
      (∫ σ, |P.mapEval (f k) (w k) σ|^2 ∂ν.toMeasure) ≤
        (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) + ε := by
  filter_upwards [map_error hν hS h hn t d hC hε] with k hk P hP
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hk P hP))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
