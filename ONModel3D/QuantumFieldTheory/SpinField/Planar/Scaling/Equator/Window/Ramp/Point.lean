module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The only noisy terminal comparison concerns one spin and its
nearest neighbours. Other exact and noisy observations are eliminated
by private processing and by the true-spin Gibbs property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}
    {i : Site} {W U J Q : Finset Site} {s : ℝ}

/-- All channels of the same normalized precision. -/
def flat (W : Finset Site) (s : ℝ) : Panel := ⟨W, fun _ => s ^ 2⟩

theorem flat_union (W U : Finset Site) (s : ℝ) :
    (flat (W ∪ U) s).read = (flat W s).read ∪ (flat U s).read :=
  image_union _ _

def boundary (i : Site) := neighborhood {i} \ {i}

namespace Table

variable (T : Table ν)

/-- A comparison involving one white reading and one exact spin.
Only the neighbours of the spin are used on the other side. -/
def point (i : Site) (s : ℝ) : ℝ :=
  cmi T.H (truth {i}) (flat {i} s).read (truth (boundary i))

theorem point_nonneg (i : Site) (s : ℝ) : 0 ≤ T.point i s :=
  T.ssa.cmi_nonneg_of_disjoint (truth_disjoint disjoint_sdiff)

theorem neighbors (hν : IsFreeBoundaryState betaChi ν) (hu : i ∉ U) (s : ℝ) :
    cmi T.H (truth {i}) (flat {i} s).read (truth U) ≤ T.point i s := by
  have he : neighborhood {i} ⊆ boundary i ∪ {i} := by
    rw [boundary, union_comm, union_sdiff_of_subset (subset_neighborhood _)]
  have h0 : cmi T.H (truth U) (truth (boundary i)) (truth {i}) = 0 := by
    rw [cmi_symm, T.exact_cost, cut hν (by simpa using hu) he]
  have hp : cmi T.H (truth U) (truth (boundary i) ∪ truth {i}) (flat {i} s).read = 0 := by
    apply T.private_channels
    rw [sites_read]
    exact fun x hx => mem_union_right _ ((mem_truth _ _).mpr hx)
  have hz : truth U ∩ (flat {i} s).read ⊆ truth (boundary i) :=
    fun _ hx => False.elim (disjoint_left.mp (truth_read _ _) (mem_inter.mp hx).1
      (mem_inter.mp hx).2)
  have hd : Disjoint {i} (boundary i) := disjoint_sdiff
  apply (reveal T.ssa (truth_disjoint hd) (truth U) (flat {i} s).read).trans
  apply add_le_of_nonpos_right
  rw [cmi_symm, union_comm (flat {i} s).read]
  apply (T.ssa.cmi_le_chain hz).trans
  rw [union_comm (flat {i} s).read, cmi_chain, h0, hp, add_zero]

/-- A spin can be revealed at the same cost after the rest of the
wall has been observed noisily and any subset has been pinned. -/
theorem addition (hν : IsFreeBoundaryState betaChi ν) (hi : i ∈ W) (hq : i ∉ Q)
    (J : Finset Site) (s : ℝ) :
    cmi T.H (truth Q) (truth J ∪ (flat W s).read) (truth {i}) ≤ T.point i s := by
  by_cases hj : i ∈ J
  · refine le_trans (le_of_eq ?_) (T.point_nonneg i s)
    apply T.private_channels
    rw [sites_truth]
    intro x hx
    rw [mem_singleton.mp hx]
    exact mem_union_left _ ((mem_truth _ _).mpr hj)
  let D := truth J ∪ (flat (W \ {i}) s).read
  let U := J ∪ (W \ {i}) ∪ Q
  have hu : i ∉ U := by simp [U, hj, hq]
  have hd : Disjoint (truth {i}) D :=
    disjoint_union_right.mpr ⟨truth_disjoint (by simpa using hj), truth_read _ _⟩
  have hp : Disjoint (truth {i}) (truth U) := truth_disjoint (by simpa using hu)
  have he : truth J ∪ (flat W s).read = (flat {i} s).read ∪ D := by
    have hh : (flat W s).read = (flat {i} s).read ∪ (flat (W \ {i}) s).read := by
      rw [← flat_union, union_sdiff_of_subset (singleton_subset_iff.mpr hi)]
    rw [hh]
    unfold D
    ac_rfl
  have hm : cmi T.H (truth {i}) ((flat {i} s).read ∪ truth U) (D ∪ truth Q) = 0 := by
    apply T.private_channels
    unfold D
    rw [sites_union, sites_union, sites_truth, sites_read, sites_truth]
    exact fun x hx => mem_union_right _ ((mem_truth _ _).mpr hx)
  rw [cmi_symm, he]
  exact (process T.ssa hp hd hm).trans (T.neighbors hν hu s)

theorem charge (hν : IsFreeBoundaryState betaChi ν) (hw : Disjoint W Q)
    (J : Finset Site) (s : ℝ) {A : Finset Site} (ha : A ⊆ W) :
    cmi T.H (truth Q) (truth J ∪ (flat W s).read) (truth A) ≤ ∑ i ∈ A, T.point i s := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [truth, image_empty, cmi, union_empty, sum_empty]
    linarith
  | @insert x A hx ih =>
    have hi := ha (mem_insert_self _ _)
    have hn := disjoint_left.mp hw hi
    have hu := ih ((subset_insert _ _).trans ha)
    rw [show insert x A = A ∪ {x} by simp, truth_union, cmi_chain,
      show truth J ∪ (flat W s).read ∪ truth A = truth (J ∪ A) ∪ (flat W s).read by
        rw [truth_union]; ac_rfl, union_singleton, sum_insert hx, add_comm (T.point x s)]
    exact add_le_add hu (T.addition hν hi hn (J ∪ A) s)

end Table

theorem Gap.sum_point {c : Site} (g : Gap c r J) (T : Table ν)
    (hν : IsFreeBoundaryState betaChi ν) (h : 1 ≤ g.width * r) (s : ℝ) :
    g.error T (g.screen s) ≤ ∑ i ∈ g.face, T.point i s :=
  (g.through_face T hν h s).trans (T.charge hν
    (g.outside.mono_right ((g.face_subset h).trans sdiff_subset)).symm J s (Subset.refl _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
