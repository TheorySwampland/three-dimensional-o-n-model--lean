module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Strip.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! # Support of the contact remainder after reindexing the strip

The enlarged sampling edge must be kept even when all magnetic
tests are far away. Away from that edge, only one extra lattice
step is lost when the magnetic hole is moved back to the point of
the force. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Prediction.Magnetic
open Difference (step thicken)

namespace Strip

variable {S : LatticeFamily} {z : Spacing → Spacing} {p : RealTest}
    {w : Word} {b : Spacing} {e : Experiment ν}

open Stress (position)
open Construction (dist_position_le)

def Edge (T : Stencil) (y : Site) : Prop :=
  ∃ i, y + step i ∉ T.sites ∨ y - step i ∉ T.sites

def Close (b : Spacing) (w : Word) (u : ℝ) (y : Site) : Prop :=
  ∃ i, ∃ x ∈ tsupport ⇑(w.test i), dist (position b y) x ≤ u

def defect (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (T : Stencil)
    (z : Spacing → Spacing) (b : Spacing) (w : Word) (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (c : ℝ) (N : ℕ) (y : Site) :=
  T.contact ν S z b w c 1 (shifted y) +
    Magnetic.read ν T z b w 1 (shifted y) (near hc b N (shifted y))

variable {x y : Site} {T : Stencil} {c u : ℝ} {N : ℕ}

theorem far_shift (h : x - shifted y ∈ box (8*N)) : x-y ∈ box (8*N+1) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)
  simp only [Pi.sub_apply,shifted,step,Pi.single_apply] at hi ⊢
  split_ifs at hi <;> omega

theorem separate (hu : b.val * ((8*N+1:ℕ):ℝ) ≤ u) (hy : ¬ Close b w u y)
    (i : Fin w.n) (h : x - y ∈ box (8*N+1)) :
    position b x ∉ tsupport ⇑(w.test i) := by
  intro hx
  refine hy ⟨i,position b x,hx,?_⟩
  rw [dist_comm]
  exact (dist_position_le b x y).trans ((mul_le_mul_of_nonneg_left
    (by rw [dist_eq_norm]; exact mem_box_norm.mp h) b.property.le).trans hu)

theorem defect_zero (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (hu : b.val * ((8*N+1:ℕ):ℝ) ≤ u) (he : ¬ Edge T y) (hy : ¬ Close b w u y) :
    defect ν S T z b w hc c N y = 0 := by
  refine clean hc ⟨?_,?_⟩ ?_
  · exact fun i => ⟨not_not.mp fun h => he ⟨i,Or.inl h⟩,not_not.mp fun h => he ⟨i,Or.inr h⟩⟩
  · intro i
    refine ⟨separate hu hy i (x := y) ?_,separate hu hy i (x := y+step 1) ?_,
      separate hu hy i (x := y-step 1) ?_⟩ <;>
      apply Fintype.mem_piFinset.mpr <;> intro k <;> apply Finset.mem_Icc.mpr <;>
      simp only [Pi.sub_apply,Pi.add_apply,step,Pi.single_apply]
    · omega
    · split_ifs <;> omega
    · split_ifs <;> omega
  intro i x hx hh
  have ht : w.test i (position b x) ≠ 0 :=
    (Construction.finite_position_support b (hc i)).mem_toFinset.mp hx
  exact separate hu hy i (far_shift hh)
    (subset_tsupport _ (Function.mem_support.mpr ht))

open scoped Classical in
theorem residue_eq (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (hu : b.val * ((8*N+1:ℕ):ℝ) ≤ u) :
    residue ν S T z b w hc c N =
      ∑ y ∈ (scope T).filter (fun y => Edge T y ∨ Close b w u y),
        weight T b w y * defect ν S T z b w hc c N y := by
  symm
  refine Finset.sum_subset (Finset.filter_subset ..) ?_
  intro y hy hn
  have hh := not_or.mp (fun h => hn (Finset.mem_filter.mpr ⟨hy,h⟩))
  rw [defect_zero hc hu hh.1 hh.2,mul_zero]

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
