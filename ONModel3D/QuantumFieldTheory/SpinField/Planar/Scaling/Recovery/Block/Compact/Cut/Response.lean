module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Small

/-! A uniform price for cutting out the first support, without a
diameter or a cardinality bound on the second support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Shell.Delete (cut)
open XY.Current (internalBonds mem_internal)
open Critical (mem_box_norm)

theorem response (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, ∀ {n : ℕ}, 1 ≤ n → ∀ {A B : Finset Site}, A ⊆ box (M*n) →
      (∀ x ∈ A, ∀ y ∈ B, 4*(n:ℝ) ≤ ‖x-y‖) → ∀ Ω : Finset Site,
      Angle.UniformCross Ω (belt A n) (A ∪ B) C := by
  obtain ⟨C, _, hc⟩ := Angle.uniformCross_ratio ht (show 0 ≤ (M:ℝ) + 3 by positivity)
  let V := box ((M+3)*4)
  refine ⟨max C ((incidentBonds V).card * betaChi), ?_⟩
  intro n hn A B ha hs Ω
  by_cases hl : 5 ≤ n
  · refine Angle.UniformCross.mono (hc n (by exact_mod_cast hl) 0 Ω _ _ ?_ ?_) (le_max_left _ _)
    · intro x hx
      rw [sub_zero]
      exact size hn ha hx
    exact fun _ hx _ hy => gap hn hs hx hy
  refine (small (D := Ω) (V := V) (away hn hs) ?_).mono (le_max_right _ _)
  intro x hx
  refine mem_box_norm.mpr ((size hn ha hx).trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n ≤ 4 by omega)) (by positivity)

theorem marginal_bound (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {A B : Finset Site}, A ⊆ box (M*n) →
      (∀ x ∈ A, ∀ y ∈ B, 4*(n:ℝ) ≤ ‖x-y‖) → ∀ {Ω : Finset Site} (o : ↥Ω) (z : ↥Ω → Circle),
      marginal (region Ω (A ∪ B)) (induced betaChi o Ω) z ≤ C *
        marginal (region Ω (A ∪ B))
          (Tube.weight betaChi o (internalBonds Ω \ cut (thick A (2*n)))) z := by
  obtain ⟨C, hc⟩ := response ht M
  refine ⟨Real.exp (2*C^2), Real.one_le_exp_iff.mpr (by positivity), ?_⟩
  intro n hn A B ha hs Ω o z
  rw [← Tube.weight_internal]
  refine Tube.marginal_upper_lattice o Finset.sdiff_subset (Finset.Subset.refl _) ?_
    (away hn hs) (hc hn ha hs Ω) z
  intro e he
  obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp he
  exact mem_internal.mp (ends hn (by_contra fun h => hv (Finset.mem_sdiff.mpr ⟨hu, h⟩)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
