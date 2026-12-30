module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Chain
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Removing a finite union of circular seams from a bounded open
window does not change its algebra. Closed subsets of these seams
can be removed as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

structure Seam (M : Set ℂ → VonNeumannAlgebra H) (E : Set ℂ) : Prop where
  closed : IsClosed E
  remove : ∀ {A}, IsOpen A → Bornology.IsBounded A → M A = M (A \ E)

theorem Seam.empty (M : Set ℂ → VonNeumannAlgebra H) : Seam M ∅ :=
  ⟨isClosed_empty,by intro A _ _; rw [sdiff_empty]⟩

theorem Seam.mono (s : Seam M F) (w : Seamless M) (h : E ⊆ F) (he : IsClosed E) : Seam M E := by
  refine ⟨he,fun ha hb => le_antisymm ?_ (w.planar.isotone sdiff_subset)⟩
  exact (s.remove ha hb).le.trans (w.planar.isotone (fun _ hy => ⟨hy.1,fun hx => hy.2 (h hx)⟩))

theorem Seam.union (s : Seam M E) (t : Seam M F) : Seam M (E ∪ F) := by
  refine ⟨s.closed.union t.closed,fun ha hb => ?_⟩
  rw [s.remove ha hb,t.remove (ha.sdiff s.closed) (hb.subset sdiff_subset)]
  exact congrArg M (Set.ext fun _ => by simp [and_assoc])

theorem Seam.family [Fintype ι] {D : ι → Set ℂ} (s : ∀ i, Seam M (D i)) :
    Seam M (⋃ i, D i) := by
  classical
  have he (S : Finset ι) : Seam M (⋃ i ∈ S, D i) := by
    induction S using Finset.induction_on with
    | empty => simpa using Seam.empty M
    | insert i S _ ih =>
      rw [show (⋃ j ∈ insert i S, D j) = D i ∪ ⋃ j ∈ S, D j by
        ext y
        simp]
      exact (s i).union ih
  simpa using he Finset.univ

theorem circle (w : Seamless M) (z : ℂ) (hr : 0 < r) : Seam M (sphere z r) := by
  refine ⟨isClosed_sphere,?_⟩
  intro A ha hb
  refine le_antisymm (w.cover r hr A ha hb z _ ?_) (w.planar.isotone sdiff_subset)
  intro y hy
  obtain ⟨d,hd,he⟩ := Metric.isOpen_iff.mp (ha.sdiff isClosed_sphere) y hy
  exact ⟨d,hd,he.trans sdiff_subset,w.planar.isotone he⟩

theorem disk (w : Seamless M) (z : ℂ) (hr : 0 < r) : Seam M (frontier (ball z r)) := by
  rw [frontier_ball _ hr.ne']
  exact circle w z hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
