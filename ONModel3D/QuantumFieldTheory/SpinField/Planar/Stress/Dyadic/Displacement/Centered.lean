module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Order

/-!
# Symmetric lattice differences on the same mirror scale
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.LatticeMaximalCorrelation (Normal shift_incr shift_smul)

/-- The central difference divided by the two-cell distance. -/
def central (i : Fin 3) (X : Observable) : Observable :=
  ((2 : ℝ)⁻¹) • (shift (step i) X - shift (-step i) X)

def centralWord : List (Fin 3) → Observable → Observable
  | [], X => X
  | i :: I, X => central i (centralWord I X)

theorem negative_mem (i : Fin 3) : -step i ∈ box 1 := by
  simpa only [mem_box_norm, norm_neg] using step_mem i

theorem central_eq (i : Fin 3) (X : Observable) :
    central i X = ((2 : ℝ)⁻¹) • (incr (step i) X + shift (-step i) (incr (step i) X)) := by
  rw [central, incr, shift_sub, shift_shift, neg_add_cancel, shift_zero, sub_add_sub_cancel]

theorem InBox.central (hX : InBox ν r X) (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) :
    InBox ν (r + 1) (central i X) :=
  ((hX.move hν (step_mem i)).sub (hX.move hν (negative_mem i))).smul _

theorem InBox.centralWord (hX : InBox ν r X) (hν : IsFreeBoundaryState betaChi ν)
    (I : List (Fin 3)) : InBox ν (r + I.length) (centralWord I X) := by
  induction I with
  | nil => exact hX
  | cons i I ih =>
    rw [Displacement.centralWord, List.length_cons, ← add_assoc]
    exact ih.central hν i

theorem central_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) (hs : r < s)
    (i : Fin 3) : mirror ν (central i X) s ≤ mirror ν (incr (step i) X) s := by
  let D := incr (step i) X
  have hd : InBox ν (r+1) D := hX.difference hν i
  have hb : InBox ν (r+1) (shift (-step i) D) := by
    dsimp [D]
    rw [incr, shift_sub, shift_shift, neg_add_cancel, shift_zero]
    exact (hX.enlarge (by omega : r ≤ r+1)).sub (hX.move hν (negative_mem i))
  have hc : mirror ν (shift (-step i) D) s ≤ mirror ν D s := by
    apply le_of_sq_le_sq _ (mirror_nonneg ..)
    rw [square hν hb hs, square hν hd hs,
      shift_mean hν hd.measurable, Normal.reflectedCov_shift axis
        (Threshold.reflected hν).1 _ _ hd.memLp]
    have he : 0 ≤ step i 2 := by
      by_cases h : i = 2
      · subst i
        simp
      · simp [step_other h]
    rw [axis, Normal.axis_ht, Pi.neg_apply]
    exact add_le_add_left (axis.reflectedCov_antitone (Threshold.reflected hν).1
      (InBox.slab hd) (by omega) (by omega)) _
  rw [central_eq, Shell.mirror_smul, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
    inv_mul_le_iff₀ (by norm_num : 0 < (2:ℝ)), two_mul]
  exact (add_le hν (hd.enlarge hs) (hb.enlarge hs)).trans (add_le_add le_rfl hc)

theorem commute (i j : Fin 3) (X : Observable) :
    incr (step i) (central j X) = central j (incr (step i) X) := by
  simp only [central, incr, shift_sub, shift_smul, ← smul_sub]
  rw [QFTInfra.LatticeMaximalCorrelation.shift_comm (step j) (step i),
    QFTInfra.LatticeMaximalCorrelation.shift_comm (-step j) (step i), sub_sub_sub_comm]

theorem incr_word (i : Fin 3) (I : List (Fin 3)) (X : Observable) :
    incr (step i) (centralWord I X) = centralWord I (incr (step i) X) := by
  induction I with
  | nil => rfl
  | cons j I ih => rw [centralWord, commute, ih, centralWord]

theorem incr_forward (i : Fin 3) (I : List (Fin 3)) (X : Observable) :
    incr (step i) (differences I X) = differences I (incr (step i) X) := by
  have hc (j : Fin 3) (Y : Observable) :
      incr (step i) (incr (step j) Y) = incr (step j) (incr (step i) Y) := by
    simp only [incr, shift_sub]
    rw [QFTInfra.LatticeMaximalCorrelation.shift_comm (step i) (step j), sub_sub_sub_comm]
  induction I with
  | nil => rfl
  | cons j I ih => rw [differences, hc, ih, differences]

theorem centralWord_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (I : List (Fin 3)) (hs : r + I.length ≤ s) :
    mirror ν (centralWord I X) s ≤ mirror ν (differences I X) s := by
  induction I generalizing r X with
  | nil => exact le_rfl
  | cons i I ih =>
    rw [List.length_cons] at hs
    rw [centralWord, differences]
    refine (central_le hν (hX.centralWord hν I) (by omega) i).trans ?_
    rw [incr_word, incr_forward]
    exact ih (hX.difference hν i) (by omega)

theorem centralWord_half (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (I : List (Fin 3)) (hr : r ≤ s/2) (hI : I.length ≤ s - s/2) :
    mirror ν (centralWord I X) s ≤
      (4 * stepCost * I.length / s)^I.length * mirror ν X (s/2) :=
  (centralWord_le hν hX I (by omega)).trans (differences_half hν hX I hr hI)

/-- The actual lattice divergence, with both one-step neighbors and the
normalizing factor 1/2. -/
def divergence (U : SpinConfiguration 2 → Tensor) (j : Fin 3) : Observable :=
  ∑ i : Fin 3, central i (fun σ => U σ i j)

theorem divergence_le (hν : IsFreeBoundaryState betaChi ν) {U : SpinConfiguration 2 → Tensor}
    (hU : ∀ i j, InBox ν r (fun σ => U σ i j)) (j : Fin 3) {h : ℕ}
    (hr : r ≤ h) (hs : h < s) :
    mirror ν (divergence U j) s ≤
      stepCost / ((s - h : ℕ) : ℝ) * ∑ i : Fin 3, mirror ν (fun σ => U σ i j) h := by
  rw [divergence, Finset.mul_sum]
  refine (sum_le hν
    (fun i _ => ((hU i j).central hν i).enlarge (by omega : r+1 ≤ s))).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    (central_le hν (hU i j) (by omega) i).trans (gradient hν (hU i j) hr hs i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
