module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Positive

/-! The relative error of one further positive label after finitely many positive labels,
replica/coefficient.md (1), for nonnegative windows. The error is at most the root of the
number of labels times the deficit of the two windows, without any loss from the size of
the mass. The squared decrements of the logarithmic derivative add up to the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row

open Product

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {P : Multiset (I → ℝ)} {W f : I → ℝ}

theorem mass_zero (u v : E → I) (J : E → ℝ) (i j : Fin N) (W : I → ℝ) : mass u v J i j W 0 = 1 := by
  simp [mass, table_empty]

theorem slope_zero (u v : E → I) (J : E → ℝ) (i j : Fin N) (W f : I → ℝ) :
    slope u v J i j W f 0 = two u v J i j f W := by
  simp [slope, table_empty, mass, two]

/-- The initial curvature is the deficit. -/
theorem bend_zero (u v : E → I) (J : E → ℝ) (i j : Fin N) (W f : I → ℝ) :
    bend u v J i j W f 0 = deficit u v J i j W f f := by
  have h1 : mass u v J i j W (f ::ₘ f ::ₘ 0) = table u v J i j {W, W} {f, f} / 2 := by
    rw [table_symm]
    simp [mass, Multiset.replicate_succ, Multiset.insert_eq_cons]
  rw [bend, slope_zero, mass_zero, div_one, h1, deficit, two, two, table_symm u v J i j {W} {f}, sq]

theorem bend_nonneg [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass u v J i j W P) : 0 ≤ bend u v J i j W f P := by
  have h := (mass_step hij hJ hW hf hf hP hm).1
  rw [bend, slope, div_pow, sub_nonneg, div_le_div_iff₀ hm (pow_pos hm 2)]
  nlinarith [mul_le_mul_of_nonneg_left h hm.le]

/-- The accumulated decrease is paid by the accumulated curvature, for further labels `P` in
the presence of a table `Q`. -/
theorem slope_base [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f)
    {Q : Multiset (I → ℝ)} (hQ : ∀ g ∈ Q, 0 ≤ g) (hP : ∀ g ∈ P, 0 ≤ g)
    (hm : 0 < mass u v J i j W (P + Q)) :
    slope u v J i j W f (P + Q) ≤ slope u v J i j W f Q ∧
      (slope u v J i j W f Q - slope u v J i j W f (P + Q)) ^ 2 ≤
        P.card * (bend u v J i j W f Q - bend u v J i j W f (P + Q)) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons p P ih =>
    obtain ⟨hp, hP⟩ := Multiset.forall_mem_cons.mp hP
    rw [Multiset.cons_add] at hm ⊢
    have hPQ : ∀ g ∈ P + Q, 0 ≤ g := fun g hg => (Multiset.mem_add.mp hg).elim (hP g) (hQ g)
    have hm' := mass_pos hij hJ hW hp hPQ hm
    obtain ⟨h1, h2⟩ := ih hP hm'
    obtain ⟨h3, h4⟩ := mass_step hij hJ hW hf hp hPQ hm'
    have h4 := h4 hm
    have h5 : slope u v J i j W f (p ::ₘ (P + Q)) ≤ slope u v J i j W f (P + Q) := by
      rw [slope, slope, div_le_div_iff₀ hm hm']
      linarith only [h3]
    refine ⟨h5.trans h1, ?_⟩
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    set D := slope u v J i j W f Q - slope u v J i j W f (P + Q)
    set d := slope u v J i j W f (P + Q) - slope u v J i j W f (p ::ₘ (P + Q))
    set s := bend u v J i j W f Q - bend u v J i j W f (P + Q) with hsd
    set t := bend u v J i j W f (P + Q) - bend u v J i j W f (p ::ₘ (P + Q))
    have hk : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have ht : 0 ≤ t := (sq_nonneg d).trans h4
    have hs : 0 ≤ s := by
      rcases hk.eq_or_lt with h | h
      · have hc : P = 0 := Multiset.card_eq_zero.mp (by exact_mod_cast h.symm)
        simp only [hsd, hc, zero_add, sub_self, le_refl]
      · exact nonneg_of_mul_nonneg_right ((sq_nonneg D).trans h2) h
    have hDd : 2 * (D * d) ≤ P.card * t + s := by
      have h6 : (D * d) ^ 2 ≤ P.card * s * t := by
        rw [mul_pow]
        exact mul_le_mul h2 h4 (sq_nonneg d) (mul_nonneg hk hs)
      refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg hk ht) hs)
      nlinarith [sq_nonneg (P.card * t - s)]
    have e1 : slope u v J i j W f Q - slope u v J i j W f (p ::ₘ (P + Q)) = D + d := by
      simp only [D, d]; ring
    have e2 : bend u v J i j W f Q - bend u v J i j W f (p ::ₘ (P + Q)) = s + t := by
      simp only [hsd, t]; ring
    rw [e1, e2]
    nlinarith

/-- The accumulated decrease from the empty table. -/
theorem slope_loss [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass u v J i j W P) :
    slope u v J i j W f P ≤ two u v J i j f W ∧
      (two u v J i j f W - slope u v J i j W f P) ^ 2 ≤
        P.card * (deficit u v J i j W f f - bend u v J i j W f P) := by
  have h := slope_base (Q := 0) hij hJ hW hf (by simp) hP (by rwa [add_zero])
  rwa [add_zero, slope_zero, bend_zero] at h

/-- replica/coefficient.md (1), first order. -/
theorem mass_error (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass u v J i j W P) :
    mass u v J i j W (f ::ₘ P) / mass u v J i j W P ≤ two u v J i j f W ∧
      |mass u v J i j W (f ::ₘ P) / mass u v J i j W P - two u v J i j f W| ≤
        √(P.card * deficit u v J i j W f f) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have h0 (Q M : Multiset (I → ℝ)) : table u v J i j (f ::ₘ Q) M = 0 := by
      have h (σ : I → Spin N) : labels i j (f ::ₘ Q) M σ = 0 := by simp [labels, value]
      simp [table, h, LeeYang.mean]
    have h1 : two u v J i j f W = 0 := h0 0 {W}
    rw [mass, h0, zero_div, zero_div, h1, sub_zero, abs_zero]
    exact ⟨le_rfl, Real.sqrt_nonneg _⟩
  obtain ⟨h1, h2⟩ := slope_loss hij hJ hW hf hP hm
  refine ⟨h1, ?_⟩
  rw [abs_sub_comm]
  refine Real.abs_le_sqrt (h2.trans ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (bend_nonneg hij hJ hW hf hP hm))
    (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row
end
