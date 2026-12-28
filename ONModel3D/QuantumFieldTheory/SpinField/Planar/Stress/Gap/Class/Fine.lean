module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical

/-!
# A common template schedule for the angular shell

Select the fixed-width approximants after imposing the accuracy
of both the quadrature and one family of axial mirrors. No derivative
of a lattice observable is taken in this selection.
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

open Shell Shell.Visitor

variable {U : PointSource n} {A : Tensor} {B : ℝ}

/-- In one row test the mirrors in a compact positive interval. -/
def Near (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ) (z : Spacing → Spacing)
    (A : Tensor) {n : ℕ → ℕ} (U : PointSource n) (m k : ℕ) (r : ℕ+) : Prop :=
  ∀ h : ℕ, 1 / ((m : ℝ) + 1) ≤ (mesh (n k)).val * h →
    (mesh (n k)).val * h ≤ m + 1 →
    mirror ν (U.X k - physical Δ B z (mesh (n k)) r A) h ≤ 1 / ((m : ℝ) + 1)

theorem near_moving {R : ℕ → ℕ+} {b : ℕ → ℕ}
    (hb : Tendsto b atTop atTop)
    (he : ∀ᶠ k in atTop, Near ν Δ B z A U (b k) k (R k))
    (r : ℕ → ℕ) (u : ℝ) (hu : 0 < u)
    (hr : Tendsto (fun k => (mesh (n k)).val * r k) atTop (𝓝 u)) :
    Tendsto (fun k => mirror ν (U.X k - physical Δ B z (mesh (n k)) (R k) A) (r k))
      atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun k => mirror_nonneg ..) ?_
  filter_upwards [he, h.eventually_lt hr hu, hr.eventually_le_const (lt_add_one u),
    (tendsto_natCast_atTop_atTop.comp hb).eventually_ge_atTop u] with k hk h₁ h₂ h₃
  exact hk _ h₁.le (h₂.trans (add_le_add h₃ le_rfl))

/-- Compatibility with a shrinking magnetic pair tested one row
at a time gives one simultaneous representative of the null class. -/
theorem exists_substitute (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hu : U.Degree 3) (hA : UnitTest A)
    (he : Compatible (mesh ∘ n) (Near ν Δ B z A U))
    (F : ℕ → Observable → ℝ)
    (hf : ∀ᶠ t : ℝ in 𝓝[>] 0, Tendsto
      (fun k => F k (physical Δ B z (mesh (n k)) (width t (mesh (n k))) A))
        atTop (𝓝 0)) :
    ∃ V : PointSource n, (U.sub V).Null ∧ Tendsto (fun k => F k (V.X k)) atTop (𝓝 0) := by
  let P := fun m k r => Near ν Δ B z A U m k r ∧
    |F k (physical Δ B z (mesh (n k)) r A)| ≤ 1 / ((m : ℝ) + 1)
  have hp : Compatible (mesh ∘ n) P := by
    intro m
    filter_upwards [he m, hf] with t h₁ h₂
    have hl := h₂.abs.eventually_le_const
      (by rw [abs_zero]; positivity : |(0 : ℝ)| < 1 / ((m : ℝ)+1))
    exact h₁.and hl
  obtain ⟨R, C, hR, b, hb, hr⟩ := Shell.Visitor.select hν hS h ht B (mesh_vanishing.comp hn) hp
  let V := PointSource.stress hn hR A
  have hV : V.Degree 3 := (PointSource.stress_power hn hR hA _).degree
    (mul_pos two_pos hR.positive) zero_lt_one
  refine ⟨V, (hu.sub hV).null_of_moving hν ht hn
    (near_moving hb (hr.mono fun _ h => h.1)), ?_⟩
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hr, hlim.eventually_lt_const hε] with k hk hk'
  rw [Real.dist_eq, sub_zero]
  exact hk.2.trans_lt hk'

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
