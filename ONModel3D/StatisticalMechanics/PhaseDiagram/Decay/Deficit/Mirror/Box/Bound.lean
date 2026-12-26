module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Fiber
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Normalize

/-! The unweighted absolute sum on a fixed code after normalizing the signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {B g W R k K : ℕ} {ε b : ℝ} {A : Layout B f} {r : Fin n → Fin B}
  {z : Tag f n → Mark}

open MeasureTheory Table.Partition
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {u : Tag f n → Mark} {Z : Finset (Tag f n → Mark)} {M : ℕ} {C Y : ℝ}

/-- A single copy of the endpoint budget, with the coarse volume still separate. -/
def rate (M W : ℕ) (C Y : ℝ) : ℝ := (C*M)^7000 * Mixed.unit W Y

theorem rate_nonneg (M W : ℕ) (C Y : ℝ) : 0 ≤ rate M W C Y := by
  unfold rate Mixed.unit
  positivity

theorem volume_nonneg (W : ℕ) : 0 ≤ Mixed.volume W := by unfold Mixed.volume; positivity

theorem Fiber.term_sum (hf : Fiber A K W r D u Z) (h : A.Good g W R k K ε b)
    (hI : Block.Input i j ν M W g C Y) (hd : 2 * #D ≤ M)
    (π : Finpartition (ends D)) (hc : ∀ P ∈ π.parts, ¬ Within group P) :
    ∑ z ∈ Z, |Block.term i j ν π (place A.p (A.w ∘ r) z)| ≤
      rate M W C Y ^ #D * Mixed.volume W ^ #(D ∩ shifted f n) := by
  have hr := rate_nonneg M W C Y
  have hv := volume_nonneg W
  rcases Z.eq_empty_or_nonempty with hZ | ⟨z,hz⟩
  · rw [hZ, sum_empty]
    positivity
  have hu (e : Fin f) : (u (.inl e)).2.2 = 0 :=
    (hf.shift hz _).symm.trans (no_shift (hf.domain z hz) e)
  have ha := allowed hu hc
  have hs := hf.determines (U := front u) true (by intro e; simp [mem_front, hu])
  have ht := hf.determines (U := (front u)ᶜ) false (by intro e; simp [mem_front, hu])
  have he := hI.term_sum ((card_ends D).trans_le hd) ha hs ht hf.injective
    (p := A.p) (fun y hy => by
      rw [← same_front (hf.domain y hy) (hf.fixed y hy)]
      exact gap h (hf.domain y hy))
    (o := place A.p (A.w ∘ r) (fun l => unpack A.p W l (u l)))
    fun y hy => place_box hI.w (hf.fixed y hy) _
  rw [Mixed.bill, card_ends, card_shifted, mul_comm 2 #D, mul_comm 2 #(D ∩ shifted f n),
    pow_mul, pow_mul, ← mul_pow] at he
  exact le_of_sq_le_sq he (by unfold rate at *; positivity)

theorem Fiber.part_sum (hf : Fiber A K W r D u Z) (h : A.Good g W R k K ε b)
    (hI : Block.Input i j ν M W g C Y) (hd : 2 * #D ≤ M) (π : Finpartition (ends D)) :
    ∑ z ∈ Z, |∏ P ∈ π.parts, part i j ν R (place A.p (A.w ∘ r) z) P| ≤
      (rate M W C Y / unit i j ν R) ^ #D * Mixed.volume W ^ #(D ∩ shifted f n) := by
  have hr := rate_nonneg M W C Y
  have hv := volume_nonneg W
  have hy := unit_nonneg i j ν R
  by_cases hc : ∀ P ∈ π.parts, ¬ Within group P
  · simp only [scale hc, abs_div, abs_pow, abs_of_nonneg hy, ← sum_div, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hf.term_sum h hI hd π hc) (by positivity)
  · simp only [scale_zero hc, abs_zero, sum_const_zero]
    positivity

theorem Fiber.connected_sum (hf : Fiber A K W r D u Z) (h : A.Good g W R k K ε b)
    (hI : Block.Input i j ν M W g C Y) (hd : 2 * #D ≤ M) :
    ∑ z ∈ Z, |connected i j ν R A.p (A.w ∘ r) z D| ≤
      (((2 * #D : ℕ) : ℝ)^2 * (rate M W C Y / unit i j ν R)) ^ #D *
        Mixed.volume W ^ #(D ∩ shifted f n) := by
  let U := (rate M W C Y / unit i j ν R) ^ #D * Mixed.volume W ^ #(D ∩ shifted f n)
  have hU : 0 ≤ U := by
    have := rate_nonneg M W C Y
    have := volume_nonneg W
    have := unit_nonneg i j ν R
    unfold U
    positivity
  calc
    _ ≤ ∑ z ∈ Z, ∑ π : Finpartition (ends D),
        |∏ P ∈ π.parts, part i j ν R (place A.p (A.w ∘ r) z) P| := by
      refine sum_le_sum fun z _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun π _ => ?_
      split
      · exact le_rfl
      · rw [abs_zero]
        exact abs_nonneg _
    _ ≤ ∑ _π : Finpartition (ends D), U := by
      rw [sum_comm]
      exact sum_le_sum fun π _ => hf.part_sum h hI hd π
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (card_partition_le (ends D)) hU).trans_eq ?_
      rw [card_ends, pow_mul, mul_pow, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
