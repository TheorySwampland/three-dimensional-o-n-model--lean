module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift.Definition

/-! A shift acts on either factor of a convolution by translation of
the antidiagonal. No choice of reference density enters this identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem jump_low {a b : ι →₀ ℕ} (x : Row ι hk) (h : b.degree < a.degree) :
    jump a x b = 0 :=
  ite_eq_right fun ha => h.not_ge (Finsupp.degree_mono ha)

omit [DecidableEq ι] in
theorem jump_add (a d : ι →₀ ℕ) (x : Row ι hk) : jump a x (d+a) = x d := by
  rw [jump,ite_eq_left le_add_self,add_tsub_cancel_right]

theorem convolve_add (x y z : Row ι hk) : convolve (x+y) z = convolve x z + convolve y z := by
  funext d
  simp only [convolve,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [times_comm, times_comm (x _), times_comm (y _)]
  exact map_add (multiply _) _ _

theorem convolve_sub (x y z : Row ι hk) : convolve x (y-z) = convolve x y - convolve x z := by
  funext d
  simp only [convolve,Pi.sub_apply,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => map_sub (multiply _) _ _

omit [DecidableEq ι] in
private theorem vanishes (x : Row ι hk) (y : regular hk) {a d : ι →₀ ℕ} (ha : ¬ a ≤ d) :
    times (jump a x d) y = 0 := by
  rw [jump,ite_eq_right ha,times_comm]
  exact map_zero (multiply _)

theorem jump_convolve (a : ι →₀ ℕ) (x y : Row ι hk) :
    convolve (jump a x) y = jump a (convolve x y) := by
  funext d
  rw [convolve]
  conv_rhs => rw [jump]
  by_cases h : a ≤ d
  · rw [ite_eq_left h,convolve]
    have hs : (antidiagonal d).filter (fun p => a ≤ p.1) ⊆ antidiagonal d :=
      filter_subset _ _
    rw [← sum_subset hs (fun p hm hp => vanishes x (y p.2) fun ha =>
      hp (mem_filter.mpr ⟨hm, ha⟩))]
    refine sum_bij' (fun p _ => (p.1-a,p.2)) (fun p _ => (p.1+a,p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hm,ha⟩ := mem_filter.mp hp
      apply HasAntidiagonal.mem_antidiagonal.mpr
      change p.1-a + p.2 = d-a
      exact add_right_cancel (show p.1-a + p.2 + a = d-a + a by
        rw [add_right_comm,tsub_add_cancel_of_le ha,tsub_add_cancel_of_le h,mem_antidiagonal.mp hm])
    · intro p hp
      refine mem_filter.mpr ⟨mem_antidiagonal.mpr ?_,le_add_self⟩
      change p.1+a + p.2 = d
      rw [add_right_comm,mem_antidiagonal.mp hp,tsub_add_cancel_of_le h]
    · intro p hp
      exact Prod.ext (tsub_add_cancel_of_le (mem_filter.mp hp).2) rfl
    · intro p _
      exact Prod.ext (add_tsub_cancel_right ..) rfl
    · intro p hp
      rw [jump, ite_eq_left (mem_filter.mp hp).2]
  rw [ite_eq_right h]
  refine sum_eq_zero fun p hp => ?_
  exact vanishes x (y p.2) fun ha =>
    h (ha.trans (le_self_add.trans_eq (mem_antidiagonal.mp hp)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
