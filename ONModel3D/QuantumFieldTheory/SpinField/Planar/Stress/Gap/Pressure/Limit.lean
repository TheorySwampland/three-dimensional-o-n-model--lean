module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Moments
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Series
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Exponential testing at a fixed dose

Uniform annular control at twice the absolute field strength provides
a summable upper bound for the signed Taylor coefficients. The profile
can change at each mesh index.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}

open Report (size)

theorem QuietWeight.exponential (hX : QuietWeight ν z n v X C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hv : 0 < v) (hd : 0 < D) {w : ℕ → Site → ℝ}
    (hw : ∀ᶠ j in atTop, Profile ν D (4 * size v (n j)) (w j)) :
    Tendsto (fun j => pairing ν (X j) (potential (4 * size v (n j)) (w j))) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := profile_exp hν hS h hn hv hd
  let F (j) := signal (4 * size v (n j)) (w j)
  let f (j) := term ν (X j) (F j)
  have hs (r : ℕ) : Tendsto (fun j => f j r) atTop (𝓝 0) := by
    have he := (hX.powers hν hS h hn hv hd hw r).div_const (r.factorial : ℝ)
    rw [zero_div] at he
    exact he
  have hf (j) : Continuous (F j) := continuous_signal _ _
  have he : ∀ᶠ j in atTop, ∀ r, ‖f j r‖ ≤ (1/2:ℝ)^r * (C*B) := by
    filter_upwards [hw,hb,hX.dominates] with j hprof hbound hdom r
    have hl : DependsOn (F j) (Report.window 128 (size v (n j)) : Set Site) := by
      intro σ τ e
      exact Finset.sum_congr rfl fun x hx => by rw [e x (middle_window _ hx)]
    exact (hdom.term_bound hX.positive.le (hf j) hl r).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound _ hprof) hX.positive.le)
        (by positivity))
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ => 0) (geometric_sum (C*B)) hs he
  rw [tsum_zero] at ht
  exact ht.congr fun j => (real_expansion ν (hX.bounded j) (hf j)).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
