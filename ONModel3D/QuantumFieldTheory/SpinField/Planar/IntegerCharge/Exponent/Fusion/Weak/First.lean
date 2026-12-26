module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Book
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Budget

/-! The two shapes determine a common shell and hence a bound that
works for every choice of the ultrafilter of scale ratios. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q : Pair}

private theorem bounds (h : Quad.Data ν S z μ Δ α) (hp : Safe P) (hq : Safe Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : End, ∀ᶠ r in A.F,
      0 ≤ Ordered.m ν z α r P Q ∧ Ordered.m ν z α r P Q ≤ B := by
  obtain ⟨H,hH,hP⟩ := Ordered.neighborhood P hp.1 hp.2.1 hp.2.2
  obtain ⟨J,_,hQ⟩ := Ordered.neighborhood Q hq.1 hq.2.1 hq.2.2
  obtain ⟨C,hC⟩ := Estimate.book h
  obtain ⟨B,hB⟩ := Ordered.budget h hC (hH.trans (le_max_left H J))
  refine ⟨B, zero_lt_one.trans_le hB.1, fun A => ?_⟩
  have ht : Tendsto (fun r => 16 * (max H J)^2 * r) A.F (𝓝 0) := by
    simpa only [mul_zero, id] using A.zero.const_mul (16 * (max H J)^2)
  filter_upwards [A.pos, ht.eventually_le_const zero_lt_one] with r hr hg
  exact Ordered.m_bound h hC hB (hP.self_of_nhds.mono (le_max_left H J))
    (hQ.self_of_nhds.mono (le_max_right H J)) hr hg

theorem first_limit (h : Quad.Data ν S z μ Δ α) (A : End) (hp : Safe P) (hq : Safe Q) :
    Tendsto (fun r => Ordered.m ν z α r P Q) A.F (𝓝 (first ν z α A P Q)) := by
  obtain ⟨B,_,hB⟩ := bounds h hp hq
  exact Window.real_cluster A.path (C := B) ((hB A).mono fun _ hr =>
    (abs_of_nonneg hr.1).trans_le hr.2)

theorem first_bounds (h : Quad.Data ν S z μ Δ α) (hp : Safe P) (hq : Safe Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : End, 0 ≤ first ν z α A P Q ∧ first ν z α A P Q ≤ B := by
  obtain ⟨B,hB,hb⟩ := bounds h hp hq
  refine ⟨B,hB,fun A => ?_⟩
  have ht := first_limit h A hp hq
  exact ⟨ge_of_tendsto ht ((hb A).mono fun _ hr => hr.1),
    le_of_tendsto ht ((hb A).mono fun _ hr => hr.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
