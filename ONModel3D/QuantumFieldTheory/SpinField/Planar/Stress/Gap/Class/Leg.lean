module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical

/-!
# Rigid flux on a magnetic leg

After splitting the stress into magnetic pairs, a rigid motion acts
on one endpoint at a time. The other endpoint and the unrecognized
tensor remain as separated spectators.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open PointSource

variable {Y : PointSource n}

/-- The other two insertions are a spin and the distant tensor.
The rigid flux on the first leg has degree at most Δ+1. -/
structure Leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (Δ : ℝ)
    {n : ℕ → ℕ} (Y : PointSource n) where
  source : PointSource n
  degree : source.Degree (Δ + 1)
  hidden : source.Invisible ν (magneticTests z)
  color : Fin 2
  sites : ℕ → Fin 3 → Site
  center : Config 2 3
  apart : Function.Injective center
  moves : Tendsto (fun k => position (mesh (n k)) ∘ sites k) atTop (𝓝 center)
  value : ℝ
  limit : Tendsto (fun k =>
    PointSource.reading ν ![source, spin z n color, Y] id k (sites k)) atTop (𝓝 value)

/-- A finite linear combination at one fixed nonzero splitting
distance. No uniform bound on the coefficients is required. -/
structure Split (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ : ℝ) {n : ℕ → ℕ} (Y : PointSource n) where
  count : ℕ
  weight : Fin count → ℝ
  leg : Fin count → Leg ν z Δ Y

def Split.value (P : Split ν z Δ Y) : ℝ := ∑ i, P.weight i * (P.leg i).value

theorem Leg.zero (F : Leg ν z Δ Y) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hY : Y.Degree 3)
    (hv : LowerVacuum ν (magneticTests z)) (h4 : Fourth ν a) (ha : 2 < a) :
    F.value = 0 := by
  have hz := F.hidden.null_of_le hn F.degree (by linarith only [h.upper]) hv h4 ha
  obtain ⟨C, hC, hspin⟩ := spin_power hν hS h ht
  let U := ![F.source, spin z n F.color, Y]
  let b : Fin 3 → ℝ := ![Δ+1, Δ, 3]
  have hd (i : Fin 3) : (U i).Degree (b i) := by
    fin_cases i
    · exact F.degree
    · exact (hspin hn F.color _).degree hC zero_lt_one
    · exact hY
  exact tendsto_nhds_unique F.limit (reading_zero hν ht hn hd (l := id) 0 hz F.apart F.moves)

theorem Split.zero (P : Split ν z Δ Y) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hY : Y.Degree 3)
    (hv : LowerVacuum ν (magneticTests z)) (h4 : Fourth ν a) (ha : 2 < a) :
    P.value = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(P.leg i).zero hν hS h ht hn hY hv h4 ha, mul_zero]

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
