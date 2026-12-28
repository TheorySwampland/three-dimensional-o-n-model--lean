module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Volume
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Threshold
import Mathlib.Tactic

/-! The lower envelope of one random cone per site gives a monotone
random threshold cut. Its definition also covers an empty source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory High Displacement
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

def cut (A : Finset (Torus L b d)) (z : ℝ) (ξ : Torus L b d → ℝ) : Finset (Torus L b d) :=
  Finset.univ.filter fun x => ∀ u ∈ A, ∀ j, z ≤ gap u x + gap j x + ξ j

theorem mem_cut : i ∈ cut A z ξ ↔ ∀ u ∈ A, ∀ j, z ≤ gap u i + gap j i + ξ j := by
  simp [cut]

theorem notMem_cut : i ∉ cut A z ξ ↔ ∃ u ∈ A, ∃ j, gap u i + gap j i + ξ j < z := by
  simp [mem_cut]

theorem mem_plain : i ∈ cut A z 0 ↔ ∀ u ∈ A, z ≤ gap u i := by
  rw [mem_cut]
  constructor
  · intro h u hu
    simpa only [gap_self, Pi.zero_apply, add_zero] using h u hu i
  · intro h u hu j
    rw [Pi.zero_apply, add_zero]
    exact (h u hu).trans (le_add_of_nonneg_right (gap_nonneg _ _))

theorem cut_mono {η : Torus L b d → ℝ} (hle : ξ ≤ η) :
    cut A z ξ ⊆ cut A z η := fun _ hx => mem_cut.mpr fun u hu j =>
  (mem_cut.mp hx u hu j).trans (add_le_add le_rfl (hle j))

theorem cut_raise (t : ℝ) :
    cut A z (ξ + raise Finset.univ t) ⊆ cut A (z - t) ξ := by
  intro x hx
  refine mem_cut.mpr fun u hu j => ?_
  have := mem_cut.mp hx u hu j
  simpa only [sub_le_iff_le_add, Pi.add_apply, raise_apply, Finset.mem_univ, ite_true,
    add_assoc] using this

theorem measurable_cut (A : Finset (Torus L b d)) (W : Finset (Torus L b d) → ℝ) :
    Measurable fun p : ℝ × (Torus L b d → ℝ) => W (cut A p.1 p.2) := by
  let g (f : Torus L b d → Bool) := W (Finset.univ.filter fun x => f x = true)
  let c (p : ℝ × (Torus L b d → ℝ)) (x : Torus L b d) := decide (x ∈ cut A p.1 p.2)
  have he (p : ℝ × (Torus L b d → ℝ)) : W (cut A p.1 p.2) = g (c p) := by
    refine congrArg W (Finset.ext fun x => ?_)
    simp [c]
  simp only [he]
  refine (measurable_of_countable g).comp (measurable_pi_iff.mpr fun x => ?_)
  refine measurable_to_bool ?_
  have hm : (fun p => c p x) ⁻¹' {true} = ⋂ u ∈ A, ⋂ j,
      {p : ℝ × (Torus L b d → ℝ) | p.1 ≤ gap u x + gap j x + p.2 j} := by
    ext p
    simp [c, mem_cut]
  rw [hm]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j => ?_
  exact measurableSet_le measurable_fst (measurable_const.add ((measurable_pi_apply j).comp measurable_snd))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
