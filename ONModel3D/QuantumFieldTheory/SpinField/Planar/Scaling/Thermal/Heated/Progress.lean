module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Table

/-! A uniform bound on the total displacement during cluster
enlargement. Each step increases the product of truncated distances.
The initial cutoff therefore bounds the number of steps, including
when the arity varies over all the words of a local class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Set

def depth (N : ℕ) : ℝ := (N:ℝ) * ((2*N:ℕ) * (2*N:ℕ) : ℕ)

variable {N : ℕ} {s b α t : ℝ}

theorem Table.count (a : Table N s) :
    Fintype.card (Fin (2*a.n) × Fin (2*a.n)) ≤ 2*N * (2*N) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ a.size) (Nat.mul_le_mul_left _ a.size)

theorem Table.distance (a : Table N s) (hs : 1 < s) :
    s ^ (-depth N) ≤ product a.x ∧ product a.x ≤ 1 := by
  obtain ⟨hl,hu⟩ := product_bounds hs (Nat.cast_nonneg N) (x := a.x)
    (fun i j hij => (a.cutoff i).trans (a.factors.lower i j hij))
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hs.le (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.count) (Nat.cast_nonneg N)))).trans hl,hu⟩

/-- Witness the number of previous enlargements only through the
displacement they could have incurred and the progress they made. -/
def Reach (a : Table N s) (α : ℝ) : Prop :=
  ∃ k : ℕ, s ^ (-depth N + k * α) ≤ product a.x ∧
    ∀ i, ‖a.x i‖ ≤ N+1 + k * s ^ (-5*α)

theorem initial_reach (a : Arrangement N s) (hs : 1 < s) (α : ℝ) :
    Reach (Table.initial a) α := by
  refine ⟨0,?_,fun i => ?_⟩
  · simpa only [Nat.cast_zero,zero_mul,add_zero] using ((Table.initial a).distance hs).1
  simpa only [Nat.cast_zero,zero_mul,add_zero] using Table.initial_bound a i

variable {a : Table N s} {A : Finset (Fin (2*a.n))} {i : Fin (2*a.n)}

theorem Reach.bounded (h : Reach a α) (hs : 1 < s) (hα : 0 < α)
    (hr : depth N / α ≤ s ^ (5*α)) : ∀ j, ‖a.x j‖ ≤ N+2 := by
  obtain ⟨k,hk,hw⟩ := h
  have hm : -depth N + k * α ≤ 0 := by
    by_contra! hp
    exact (Real.one_lt_rpow hs hp).not_ge (hk.trans (a.distance hs).2)
  have hle : (k:ℝ) ≤ s ^ (5*α) := ((le_div_iff₀ hα).mpr (by linarith only [hm])).trans hr
  have hsmall : (k:ℝ) * s ^ (-5*α) ≤ 1 := by
    have hp := zero_lt_one.trans hs
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp,show 5*α + -5*α = 0 by ring,Real.rpow_zero]
  intro j
  linarith only [hw j,hsmall]

theorem Reach.next (h : Reach a α) (he : Isolated a.x A s b)
    (hi : i ∈ A) (hs : 1 < s) (hb : 0 < b) (hu : 2 ≤ s ^ b)
    (ht : t ∈ Icc (s ^ (2*b)) (s ^ (3*b))) (ha : α ≤ b)
    (hc : 2 ^ (2*N * (2*N)) ≤ s ^ b) :
    Reach (Table.sample he hi hs hb hu ht) α ∧
      product a.x * s ^ α ≤ product (enlarge a.x A i t) := by
  obtain ⟨k,hk,hw⟩ := h
  have hp := zero_lt_one.trans hs
  have hstep := expanded he hi hs hb ht
  have hgain : product a.x * s ^ α ≤ product (enlarge a.x A i t) := by
    have hn : 0 ≤ product a.x := (Real.rpow_nonneg hp.le _).trans hk
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs.le ha) hn).trans
      (growth he hstep hs hb hu ((pow_le_pow_right₀ one_le_two a.count).trans hc))
  refine ⟨⟨k+1,?_,fun j => ?_⟩,hgain⟩
  · rw [Nat.cast_succ,add_mul,one_mul,← add_assoc, Real.rpow_add hp]
    exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans hgain
  change ‖enlarge a.x A i t j‖ ≤ _
  have hd : dist (a.x j) (enlarge a.x A i t j) ≤ s ^ (-5*α) := by
    by_cases hj : j ∈ A
    · exact (hstep.move j hj).trans
        (Real.rpow_le_rpow_of_exponent_le hs.le (by linarith only [ha]))
    rw [hstep.fixed j hj,dist_self]
    positivity
  have hn := norm_sub_norm_le (enlarge a.x A i t j) (a.x j)
  rw [dist_comm,dist_eq_norm] at hd
  rw [Nat.cast_succ]
  linarith only [hw j,hn,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
