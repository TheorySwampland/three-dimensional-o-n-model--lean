module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Moment
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Model
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Overlap

/-! The comparison of zero and positive field via the geometric mean
of their transverse kernels, response/overlap.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (fieldKernel torusKernel)

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

theorem third (hN : 3 ≤ N.val) (i j : Fin N) : ∃ k : Fin N, i ≠ k ∧ j ≠ k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset (Fin N))) (t := Finset.univ) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_le_two.trans_lt hN)
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, Ne.symm hk.1, Ne.symm hk.2⟩

theorem torus_overlap (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (L : Side) :
    (∑ z, torusKernel i j β h (project L) z) ≤
      ∑ z, Real.sqrt (torusKernel i j β 0 (project L) z * torusKernel i j β h (project L) z) := by
  obtain ⟨k, hik, hjk⟩ := third hN i j
  have ht := Probe.overlap_row (Torus.frame (Torus.homogeneous i j k hij hik hjk hβ) L)
    hh (b := fun _ => 1) (fun _ => zero_le_one) 0
  have hs : h • (fun _ : Cube L => (1 : ℝ)) = fun _ => h := by ext; simp
  have hz : (0 : Cube L → ℝ) = fun _ => 0 := rfl
  simpa only [Frame.K, hz, hs, Torus.homogeneous_T, sub_zero, one_mul] using ht

theorem overlap (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    (∑' x, fieldKernel β i j h x) ≤
      ∑' x, Real.sqrt (spinTwoPoint (isotropicState N β) x / N * fieldKernel β i j h x) :=
  le_of_tendsto_of_tendsto' (tendsto_sum (by omega) hij hβ hh)
    (overlap_limit (by omega) hij hβ hh).2 (torus_overlap hN hij hβ hh)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
