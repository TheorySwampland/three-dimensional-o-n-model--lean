module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Support

/-! Mirror norms along lattice paths in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

private def steps (u : Site) : ℕ := ∑ i, (u i).natAbs

private theorem steps_le {u : Site} (hu : u ∈ box r) : steps u ≤ 3 * r := by
  have h (i : Fin 3) : (u i).natAbs ≤ r := by
    obtain ⟨_,_⟩ := coord_le hu i
    omega
  simpa only [steps, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (f := fun i => (u i).natAbs)
      (g := fun _ => r) fun i _ => h i

private theorem steps_unit {u v : Site} {i : Fin 3} (he : ∀ j, j ≠ i → v j = u j)
    (hi : (v i).natAbs + 1 = (u i).natAbs) : steps v + 1 = steps u := by
  unfold steps
  have he' : ∑ j ∈ Finset.univ.erase i, (v j).natAbs =
      ∑ j ∈ Finset.univ.erase i, (u j).natAbs :=
    Finset.sum_congr rfl fun j hj => congrArg Int.natAbs (he j (Finset.mem_erase.mp hj).1)
  rw [← Finset.sum_erase_add _ (fun j => (v j).natAbs) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (u j).natAbs) (Finset.mem_univ i),
    he', add_assoc, hi]

private theorem before {u : Site} (hu : u ∈ box r) (hn : u ≠ 0) :
    ∃ v ∈ box r, steps v + 1 = steps u ∧ ∃ i, v + step i = u ∨ u + step i = v := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  have hb := coord_le hu i
  rcases lt_or_gt_of_ne hi with hi | hi
  · refine ⟨u + step i, ?_, steps_unit (i := i) ?_ ?_, i, Or.inr rfl⟩
    · rw [box_mem_iff]
      intro j
      by_cases h : i = j
      · subst j
        rw [Pi.add_apply, step_self]
        omega
      · simpa only [Pi.add_apply, step_other h, add_zero] using coord_le hu j
    · intro j hj
      rw [Pi.add_apply, step_other (Ne.symm hj), add_zero]
    · rw [Pi.add_apply,step_self]
      omega
  · refine ⟨u - step i, ?_, steps_unit (i := i) ?_ ?_, i, Or.inl (sub_add_cancel _ _)⟩
    · rw [box_mem_iff]
      intro j
      by_cases h : i = j
      · subst j
        rw [Pi.sub_apply, step_self]
        omega
      · simpa only [Pi.sub_apply, step_other h, sub_zero] using coord_le hu j
    · intro j hj
      rw [Pi.sub_apply, step_other (Ne.symm hj), sub_zero]
    · rw [Pi.sub_apply,step_self]
      omega

theorem add_le (hν : Row β ν) (hX : InBox ν s X) (hY : InBox ν s Y) :
    mirror ν (X + Y) s ≤ mirror ν X s + mirror ν Y s :=
  Detect.mirror_add_le hν hX.measurable hX.memLp hX.dependsOn
    hY.measurable hY.memLp hY.dependsOn le_rfl

theorem sub_le (hν : Row β ν) (hX : InBox ν s X) (hY : InBox ν s Y) :
    mirror ν (X - Y) s ≤ mirror ν X s + mirror ν Y s :=
  Detect.mirror_sub_le hν hX.measurable hX.memLp hX.dependsOn
    hY.measurable hY.memLp hY.dependsOn le_rfl

theorem sum_le (hν : Row β ν) {ι : Type*} {S : Finset ι}
    {F : ι → Observable} (hF : ∀ i ∈ S, InBox ν s (F i)) :
    mirror ν (∑ i ∈ S, F i) s ≤ ∑ i ∈ S, mirror ν (F i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mirror]
  | @insert i t hi ih =>
    have hFt : ∀ j ∈ t, InBox ν s (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le hν (hF i (Finset.mem_insert_self _ _)) (InBox.sum hFt)).trans
      (add_le_add le_rfl (ih hFt))

/-- Telescoping uses only edges contained in the given cube. -/
theorem path_le (hν : Row β ν) {F : Site → Observable}
    (hF : ∀ u ∈ box r, InBox ν s (F u)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u ∈ box r, ∀ i, u + step i ∈ box r → mirror ν (F (u + step i) - F u) s ≤ B)
    {u : Site} (hu : u ∈ box r) : mirror ν (F u - F 0) s ≤ 3 * r * B := by
  have aux (j : ℕ) (v : Site) (hv : v ∈ box r) (hj : steps v = j) :
      mirror ν (F v - F 0) s ≤ j * B := by
    induction j generalizing v with
    | zero =>
      by_cases h0 : v = 0
      · simp [h0, mirror]
      · obtain ⟨_, _, _, _⟩ := before hv h0
        omega
    | succ j ih =>
      by_cases h0 : v = 0
      · simpa [h0,mirror] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (j+1)) hB
      obtain ⟨w, hw, he, i, hi⟩ := before hv h0
      have hprev := ih w hw (by omega)
      have hnext : mirror ν (F v - F w) s ≤ B := by
        rcases hi with hi | hi
        · rw [← hi]
          exact h w hw i (hi.symm ▸ hv)
        · rw [← hi, ← neg_sub (F (v + step i)) (F v)]
          simp only [mirror, Pi.neg_apply, neg_mul_neg]
          exact h v hv i (hi.symm ▸ hw)
      have heq : F v - F 0 = (F v - F w) + (F w - F 0) := (sub_add_sub_cancel _ _ _).symm
      rw [heq, Nat.cast_succ, add_mul, one_mul, add_comm (j * B)]
      exact (add_le hν ((hF v hv).sub (hF w hw))
        ((hF w hw).sub (hF 0 (origin_mem _)))).trans (add_le_add hnext hprev)
  exact (aux _ _ hu rfl).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast steps_le hu) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement
end
