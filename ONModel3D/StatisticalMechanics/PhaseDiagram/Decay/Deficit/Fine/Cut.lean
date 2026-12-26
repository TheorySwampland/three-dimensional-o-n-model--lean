module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Point

/-! Averaging a directed cut in the graph of failures of separation. A quarter
of the total logarithmic gain can be charged to independent constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [DecidableEq ι] {i j : ι}

theorem cut_sum {H : Finset ι} (hi : i ∈ H) (hj : j ∈ H) (hne : j ≠ i) (w : ℝ) :
    ∑ U ∈ H.powerset, (if i ∈ U ∧ j ∉ U then 4*w else 0) = ∑ _ ∈ H.powerset, w := by
  let V := (H.erase i).erase j
  have hi0 : i ∉ V := fun h => notMem_erase i H (mem_erase.mp h).2
  have hj0 : j ∉ V := notMem_erase _ _
  have hi' : i ∉ insert j V := by simp [hne.symm,hi0]
  have he : insert i (insert j V) = H := by
    rw [show insert j V = H.erase i from insert_erase (mem_erase.mpr ⟨hne,hj⟩), insert_erase hi]
  rw [← he, sum_powerset_insert hi', sum_powerset_insert hi']
  simp only [sum_powerset_insert hj0, ← sum_add_distrib]
  refine sum_congr rfl fun U hU => ?_
  have h := mem_powerset.mp hU
  simp [notMem_mono h hi0,notMem_mono h hj0,hne,hne.symm]
  ring

/-- A directed cut independent of the positions, for a fixed partner at each label. -/
theorem exists_cut (D : Finset ι) (p : ι → ι) (hp : ∀ i ∈ D, p i ≠ i) (w : ι → ℝ) :
    ∃ S ⊆ D, (∀ i ∈ S, p i ∉ S) ∧ ∑ i ∈ D, w i ≤ 4 * ∑ i ∈ S, w i := by
  let H := D ∪ D.image p
  let f (U : Finset ι) := ∑ i ∈ D, if i ∈ U ∧ p i ∉ U then 4 * w i else 0
  have he : ∑ _ ∈ H.powerset, (∑ i ∈ D, w i) = ∑ U ∈ H.powerset, f U := by
    unfold f
    rw [sum_comm,sum_comm (s := H.powerset) (t := D)]
    exact sum_congr rfl fun i hi => (cut_sum (mem_union_left _ hi)
      (mem_union_right _ (mem_image_of_mem p hi)) (hp i hi) (w i)).symm
  obtain ⟨U,_,hU⟩ := exists_le_of_sum_le ⟨∅,mem_powerset.mpr (empty_subset _)⟩ he.le
  let S := D.filter fun i => i ∈ U ∧ p i ∉ U
  refine ⟨S,filter_subset _ _,fun i hi hpi => (mem_filter.mp hi).2.2 (mem_filter.mp hpi).2.1,?_⟩
  rw [mul_sum, sum_filter]
  exact hU

variable {D : Finset ι} {d : ι → ℕ} {L θ : ℝ}

omit [DecidableEq ι] in
theorem log_rate (hd : ∀ i ∈ D, 0 < L / d i) :
    Real.log (rate D L d θ) = -θ * ∑ i ∈ D, Real.log (L/d i) := by
  unfold rate
  rw [Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hd i hi) _).ne'),mul_sum]
  exact sum_congr rfl fun i hi => Real.log_rpow (hd i hi) _

theorem cut_rate (p : ι → ι) (hp : ∀ i ∈ D, p i ≠ i) (hL : 0 < L)
    (hd : ∀ i ∈ D, 1 ≤ d i) :
    ∃ S ⊆ D, (∀ i ∈ S, p i ∉ S) ∧ rate S L d (1/200) ≤ rate D L d (1/800) := by
  obtain ⟨S,hs,he,hw⟩ := exists_cut D p hp fun i => Real.log (L/d i)
  have hpos (i : ι) (hi : i ∈ D) : 0 < L/d i := by have := hd i hi; positivity
  refine ⟨S,hs,he,(Real.log_le_log_iff (rate_pos hL fun i hi => hd i (hs hi))
    (rate_pos hL hd)).mp ?_⟩
  rw [log_rate (fun i hi => hpos i (hs hi)), log_rate hpos]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
