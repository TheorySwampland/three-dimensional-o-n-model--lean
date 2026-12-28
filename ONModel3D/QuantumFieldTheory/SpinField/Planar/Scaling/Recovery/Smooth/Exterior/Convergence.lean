module

public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing covariance and second moments through a local approximation

The two inputs may have different square-integrable majorants.
This also permits truncating an unbounded outer reading.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y F G : Ω → ℝ} {u v : ℕ → Ω → ℝ}

structure Controlled (μ : Measure Ω) (X F : Ω → ℝ) (u : ℕ → Ω → ℝ) : Prop where
  target : MemLp X 2 μ
  envelope : MemLp F 2 μ
  measurable : ∀ n, Measurable (u n)
  bound : ∀ n, ∀ᵐ ω ∂μ, |u n ω| ≤ F ω
  limit : ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 (X ω))

namespace Controlled

theorem memLp (h : Controlled μ X F u) (n : ℕ) : MemLp (u n) 2 μ :=
  h.envelope.mono' (h.measurable n).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using h.bound n)

theorem mean [IsProbabilityMeasure μ] (h : Controlled μ X F u) :
    Tendsto (fun n => ∫ ω, u n ω ∂μ) atTop (𝓝 (∫ ω, X ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence F
    (fun n => (h.measurable n).aestronglyMeasurable) (h.envelope.integrable one_le_two)
    (fun n => by simpa only [Real.norm_eq_abs] using h.bound n) h.limit

theorem product (h : Controlled μ X F u) (k : Controlled μ Y G v) :
    Tendsto (fun n => ∫ ω, u n ω * v n ω ∂μ) atTop (𝓝 (∫ ω, X ω * Y ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => F ω * G ω)
    (fun n => ((h.measurable n).mul (k.measurable n)).aestronglyMeasurable)
    (h.envelope.integrable_mul k.envelope) (fun n => ?_) ?_
  · filter_upwards [h.bound n,k.bound n] with ω hω kω
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hω kω (abs_nonneg _) ((abs_nonneg _).trans hω)
  filter_upwards [h.limit,k.limit] with ω hω kω
  exact hω.mul kω

theorem second (h : Controlled μ X F u) :
    Tendsto (fun n => ∫ ω, u n ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, X ω ^ 2 ∂μ)) := by
  simp only [sq]
  exact h.product h

theorem cross [IsProbabilityMeasure μ] (h : Controlled μ X F u) (k : Controlled μ Y G v) :
    Tendsto (fun n => covariance (u n) (v n) μ) atTop (𝓝 (covariance X Y μ)) := by
  simp only [covariance_eq_sub (h.memLp _) (k.memLp _),covariance_eq_sub h.target k.target]
  exact (h.product k).sub (h.mean.mul k.mean)

theorem constant (h : MemLp X 2 μ) (hm : Measurable X) :
    Controlled μ X (fun ω => |X ω|) (fun _ => X) :=
  ⟨h, h.norm, fun _ => hm, fun _ => .of_forall fun _ => le_rfl,
    .of_forall fun _ => tendsto_const_nhds⟩

theorem uniform [IsProbabilityMeasure μ] {M : ℝ} (hX : Measurable X) (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M)
    (hm : ∀ n, Measurable (u n)) (hb : ∀ n ω, |u n ω| ≤ M)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 (X ω))) :
    Controlled μ X (fun _ => M) u :=
  ⟨MemLp.of_bound hX.aestronglyMeasurable M (by simpa only [Real.norm_eq_abs] using hM),
    memLp_const M,hm,fun n => .of_forall (hb n),hl⟩

end Controlled

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
