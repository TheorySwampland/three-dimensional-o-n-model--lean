module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample.Linear

/-! Positive weights preserve inequalities on the possible words.
Probability weights also preserve constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

variable {I : Type} {L M : List (I →₀ ℝ)} {w : I →₀ ℝ}
    {f g : List I → ℝ} {c : ℝ}

theorem Pos.tail (hl : Pos (w :: L)) : Pos L :=
  fun u hu => hl u (List.mem_cons_of_mem _ hu)

theorem Pos.append (hl : Pos L) (hm : Pos M) : Pos (L ++ M) :=
  fun u hu => (List.mem_append.mp hu).elim (hl u) (hm u)

theorem Probability.pos (hl : Probability L) : Pos L := fun u hu => (hl u hu).1

theorem Probability.tail (hl : Probability (w :: L)) : Probability L :=
  fun u hu => hl u (List.mem_cons_of_mem _ hu)

theorem Probability.append (hl : Probability L) (hm : Probability M) : Probability (L ++ M) :=
  fun u hu => (List.mem_append.mp hu).elim (hl u) (hm u)

theorem sample_mono (hl : Pos L) (h : ∀ p, Picks L p → f p ≤ g p) :
    sample L f ≤ sample L g := by
  induction L generalizing f g with
  | nil => exact h [] Picks.nil
  | cons w L ih =>
    rw [sample, sample]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (ih hl.tail fun p hp => h (i :: p) (hp.cons hi)) (hl w List.mem_cons_self i)

theorem sample_zero (L : List (I →₀ ℝ)) : sample L (fun _ => 0) = 0 := by
  simpa only [zero_mul] using sample_const_mul L 0 (fun _ => 0)

theorem sample_nonneg (hl : Pos L) (h : ∀ p, Picks L p → 0 ≤ f p) : 0 ≤ sample L f :=
  (sample_zero L).symm.le.trans (sample_mono hl h)

theorem sample_const (hl : Probability L) (c : ℝ) : sample L (fun _ => c) = c := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    have hw := (hl w List.mem_cons_self).2
    simp only [sum, mul_one] at hw
    simp only [sample, ih hl.tail, sum, ← Finset.sum_mul, hw, one_mul]

theorem sample_le_of_forall (hl : Probability L) (h : ∀ p, Picks L p → f p ≤ c) :
    sample L f ≤ c :=
  (sample_mono hl.pos (g := fun _ => c) h).trans_eq (sample_const hl c)

theorem abs_sample_le (hl : Pos L) (f : List I → ℝ) :
    |sample L f| ≤ sample L (fun p => |f p|) := by
  induction L generalizing f with
  | nil => exact le_rfl
  | cons w L ih =>
    rw [sample, sample, sum, sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hi : 0 ≤ w i := hl w List.mem_cons_self i
    rw [abs_mul, abs_of_nonneg hi]
    exact mul_le_mul_of_nonneg_left (ih hl.tail (fun p => f (i :: p))) hi

theorem abs_sample_le_of_forall (hl : Probability L) (h : ∀ p, Picks L p → |f p| ≤ c) :
    |sample L f| ≤ c :=
  (abs_sample_le hl.pos f).trans (sample_le_of_forall hl h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
