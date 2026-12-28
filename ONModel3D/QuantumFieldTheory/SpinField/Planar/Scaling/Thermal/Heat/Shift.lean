module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Boundary

/-! A real-coordinate version of the reflection comparison, valid
at the current temperature of a heated row. Each test already includes
one unit per magnetic leg. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision Filter MeasureTheory NonGaussian Harmonic
open StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {ν : State} {r : ℝ} {n : Normal} {d : ℤ}
  {x : ι → Site} {y : κ → Site} {l : ι → Fin 2} {s : κ → Fin 2}

theorem local_test (ν : State) (r : ℝ) (l : ι → Fin 2) (x : ι → Site) :
    IsLocalL2 ν.toMeasure (Set.range x) (test r l x) := by
  have hc : Continuous (test r l x) := continuous_finsetProd _ fun i _ =>
    continuous_const.mul ((EuclideanSpace.proj (l i)).continuous.comp (continuous_spin 2 (x i)))
  refine ⟨hc.measurable, hc.memLp_of_hasCompactSupport (.of_compactSpace _), fun σ τ he => ?_⟩
  exact Finset.prod_congr rfl fun i _ => by rw [he _ ⟨i,rfl⟩]

theorem joined (h : Mesh.Input ν) (n : Normal) (d : ℤ) (j : ℕ) (r : ℝ)
    (l : ι → Fin 2) (s : κ → Fin 2) (x : ι → Site) (y : κ → Site) :
    reading ν r (Sum.elim l s) (Sum.elim x (n.mirror (d-j) ∘ y)) =
      n.pair ν.toMeasure d (test r l x) (test r s y) j +
        reading ν r l x * reading ν r s y := by
  have hv := n.mirror_preserving h.reflected (d-j)
  have he := integral_map hv.measurable.aemeasurable (f := test r s y) (μ := ν.toMeasure)
    (by rw [hv.map_eq]; exact (local_test ν r s y).measurable.aestronglyMeasurable)
  rw [hv.map_eq] at he
  have hm : (∫ σ, n.reflect (d-j) (test r s y) σ ∂ν.toMeasure) = reading ν r s y := he.symm
  change _ = ProbabilityTheory.covariance (test r l x) (n.reflect (d-j) (test r s y)) ν.toMeasure + _
  rw [ProbabilityTheory.covariance_eq_sub (local_test ..).memLp
    (n.mem_reflect h.reflected _ (local_test ..).memLp), hm]
  unfold reading
  rw [sub_add_cancel]
  simp only [Pi.mul_apply, test, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem diagonal (h : Mesh.Input ν) (hx : Word.Above n d x) :
    0 ≤ n.pair ν.toMeasure d (test r l x) (test r l x) 0 ∧
    n.pair ν.toMeasure d (test r l x) (test r l x) 0 ≤
      reading ν r (Sum.elim l l) (Sum.elim x (n.mirror d ∘ x)) := by
  have he := joined h n d 0 r l l x x
  rw [Nat.cast_zero, sub_zero] at he
  rw [he]
  exact ⟨n.pair_nonneg h.reflected (Set.finite_range x) hx.support (local_test ..) _,
    le_add_of_nonneg_right (mul_self_nonneg _)⟩

/-- Bounds of the two reflected moments at the nearest plane pay for
the comparison of any two translates of the lower group. -/
theorem shift (h : Mesh.Input ν) {j m : ℕ} {A B : ℝ}
    (hx : Word.Above n d x) (hy : Word.Above n d y)
    (ha : reading ν r (Sum.elim l l) (Sum.elim x (n.mirror d ∘ x)) ≤ A)
    (hb : reading ν r (Sum.elim s s) (Sum.elim y (n.mirror d ∘ y)) ≤ B) :
    |reading ν r (Sum.elim l s) (Sum.elim x (n.mirror (d-j) ∘ y)) -
      reading ν r (Sum.elim l s) (Sum.elim x (n.mirror (d-↑(j+m)) ∘ y))| ≤
      (m : ℝ)/(2*j+1) * Real.sqrt (A * B) := by
  rw [joined h, joined h, add_sub_add_right_eq_sub]
  refine (n.pair_diff_span_le h.reflected (Set.finite_range x) hx.support
    (Set.finite_range y) hy.support (local_test ..) (local_test ..) j m).trans ?_
  have h₁ := diagonal (l := l) (r := r) h hx
  have h₂ := diagonal (l := s) (r := r) h hy
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul
    (h₁.2.trans ha) (h₂.2.trans hb) h₂.1 (h₁.1.trans (h₁.2.trans ha)))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
