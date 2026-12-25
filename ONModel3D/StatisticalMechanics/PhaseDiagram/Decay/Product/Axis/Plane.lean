module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Sum

/-! The drop of the two-point function between two parallel planes, summed over a
square, continuity/prediction.md (4). The kernel is even across the plane through
the origin, so two summations of the second difference start from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory Finset
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}
  {x : Site} {r : ℕ}

/-- Two summations of a second difference, started at a point of symmetry. -/
theorem even_drop {f : ℤ → ℝ} {B : ℝ} (he : f (-1) = f 1)
    (hB : ∀ s : ℕ, s ≤ 2 * r → |f (s + 1) - 2 * f s + f (s - 1)| ≤ B) :
    |f r - f (2 * r)| ≤ 2 * (r : ℝ) ^ 2 * B := by
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hd (s : ℕ) (hs : s ≤ 2 * r) : |f (s + 1) - f s| ≤ (s + 1) * B := by
    induction s with
    | zero =>
      have h := hB 0 (Nat.zero_le _)
      rw [Nat.cast_zero,zero_add,zero_sub,he] at h
      rw [Nat.cast_zero,Nat.cast_zero,zero_add,zero_add,one_mul]
      rw [abs_le] at h ⊢
      constructor <;> linarith only [h.1,h.2,h0]
    | succ s ih =>
      have h1 := ih (by omega)
      have h2 := hB (s + 1) hs
      rw [show ((s + 1 : ℕ) : ℤ) - 1 = s by omega] at h2
      push_cast at h1 h2 ⊢
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  have ht := sum_range_sub (fun a : ℕ => f ((r + a : ℕ) : ℤ)) r
  have hs := abs_sum_le_sum_abs (fun a : ℕ => f ((r + (a + 1) : ℕ) : ℤ) - f ((r + a : ℕ) : ℤ))
    (range r)
  have hc := sum_le_card_nsmul (range r)
    (fun a : ℕ => |f ((r + (a + 1) : ℕ) : ℤ) - f ((r + a : ℕ) : ℤ)|) (2 * r * B) fun a ha => by
      have ha' := mem_range.mp ha
      have h1 := hd (r + a) (by omega)
      have h2 : ((r + a : ℕ) : ℝ) + 1 ≤ 2 * r := by exact_mod_cast (show r + a + 1 ≤ 2 * r by omega)
      rw [show ((r + (a + 1) : ℕ) : ℤ) = ((r + a : ℕ) : ℤ) + 1 by push_cast; ring]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 h0)
  rw [card_range,nsmul_eq_mul] at hc
  rw [ht,add_zero] at hs
  rw [abs_sub_comm,show (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) by push_cast; ring]
  exact (hs.trans hc).trans_eq (by ring)

namespace IsReading

theorem even_axis (h : IsReading ν φ T) (hx : x 0 = 0) (s : ℤ) :
    T (x + Pi.single 0 (-s)) = T (x + Pi.single 0 s) := by
  refine Eq.trans ?_ (h.cubic (Equiv.refl _) (Function.update 1 0 (-1)) (fun i => by
    by_cases hi : i = 0 <;> simp [hi]) (x + Pi.single 0 s))
  congr 1
  funext i
  by_cases hi : i = 0
  · subst i
    simp [signedPermutation,hx]
  · simp [signedPermutation,hi]

/-- The drop between the planes at heights `r` and `2 * r` over a far point. -/
theorem drop_far (h : IsReading ν φ T) (hx : x 0 = 0) {n : ℕ} (hr : 1 ≤ r) (hn : 16 * r ≤ n)
    {i : Fin 3} (hi : i ≠ 0) (hxi : (n : ℤ) ≤ |x i|) :
    |T (x + Pi.single 0 (r : ℤ)) - T (x + Pi.single 0 (2 * (r : ℤ)))| ≤
      256 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 * T (axis (n / 16)) := by
  let f (s : ℤ) := T (x + Pi.single 0 s)
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd := even_drop (f := f) (r := r) (B := 128 / (n : ℝ) ^ 2 * T (axis (n / 16)))
    (h.even_axis hx 1) fun s hs => by
      let y : Site := x + Pi.single 0 (s : ℤ)
      have hy0 : y 0 = s := by simp [y,hx]
      have hyi : y i = x i := by simp [y,hi]
      have hb := h.transverse (x := y) (i := i) (m := 0) (j := n / 8) (b := n / 16) hi (by
        rw [hy0,hyi,Nat.abs_cast]
        omega)
      have e1 : y + Pi.single 0 1 = x + Pi.single 0 ((s : ℤ) + 1) := by
        rw [Pi.single_add,add_assoc]
      have e2 : y - Pi.single 0 1 = x + Pi.single 0 ((s : ℤ) - 1) := by
        rw [Pi.single_sub,add_sub_assoc]
      rw [e1,e2] at hb
      refine hb.trans ?_
      have hj : (n : ℝ) ≤ 8 * (((n / 8 : ℕ) : ℝ) + 1) := by
        exact_mod_cast (show n ≤ 8 * (n / 8 + 1) by omega)
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hj 2) (h.nonneg (axis (n / 16)))
      linarith only [hq]
  refine hd.trans_eq ?_
  ring

theorem drop_near (h : IsReading ν φ T) (hx : x 0 = 0) :
    |T (x + Pi.single 0 (r : ℤ)) - T (x + Pi.single 0 (2 * (r : ℤ)))| ≤ T (axis r) := by
  have hb (s : ℤ) (hs : (r : ℤ) ≤ s) : T (x + Pi.single 0 s) ≤ T (axis r) := by
    refine (h.le_coord _ 0).trans (h.antitone ?_)
    rw [Pi.add_apply,hx,Pi.single_eq_same]
    omega
  rw [abs_le]
  constructor <;> linarith only [hb r le_rfl,hb (2 * r) (by omega),
    h.nonneg (x + Pi.single 0 (r : ℤ)),h.nonneg (x + Pi.single 0 (2 * (r : ℤ)))]

theorem tile_drop (h : IsReading ν φ T) (hr : 1 ≤ r) (J : ℕ) :
    ∑ z ∈ tile 0 (16 * (2 ^ J * r)),
        |T (z + Pi.single 0 (r : ℤ)) - T (z + Pi.single 0 (2 * (r : ℤ)))| ≤
      5400 * (r : ℝ) ^ 2 * ∑ k ∈ range (J + 1), T (axis (2 ^ k * r)) := by
  let g (z : Site) := |T (z + Pi.single 0 (r : ℤ)) - T (z + Pi.single 0 (2 * (r : ℤ)))|
  change ∑ z ∈ _, g z ≤ _
  have hz {d : ℕ} {z : Site} (hz : z ∈ tile 0 d) : z 0 = 0 := by simpa using (mem_tile hz).1
  suffices hs : ∑ z ∈ tile 0 (16 * (2 ^ J * r)), g z ≤
      1089 * (r : ℝ) ^ 2 * T (axis r) + 4225 * (r : ℝ) ^ 2 * ∑ k ∈ range J, T (axis (2 ^ k * r)) by
    have h1 : T (axis r) ≤ ∑ k ∈ range (J + 1), T (axis (2 ^ k * r)) := by
      simpa using single_le_sum (f := fun k => T (axis (2 ^ k * r)))
        (fun k _ => h.nonneg _) (mem_range.mpr J.succ_pos)
    have h2 : ∑ k ∈ range J, T (axis (2 ^ k * r)) ≤ ∑ k ∈ range (J + 1), T (axis (2 ^ k * r)) := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (h.nonneg _)
    have h3 : 0 ≤ ∑ k ∈ range (J + 1), T (axis (2 ^ k * r)) := sum_nonneg fun k _ => h.nonneg _
    have hq := sq_nonneg (r : ℝ)
    nlinarith only [hs,mul_le_mul_of_nonneg_left h1 hq,mul_le_mul_of_nonneg_left h2 hq,
      mul_nonneg hq h3]
  induction J with
  | zero =>
    have hc := sum_le_card_nsmul (tile 0 (16 * (2 ^ 0 * r))) g (T (axis r))
      fun z hz' => h.drop_near (hz hz')
    rw [card_tile,nsmul_eq_mul] at hc
    have hr' : ((2 * (16 * (2 ^ 0 * r)) + 1 : ℕ) : ℝ) ≤ 33 * r := by
      exact_mod_cast (show 2 * (16 * (2 ^ 0 * r)) + 1 ≤ 33 * r by omega)
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr' 2)
      (h.nonneg (axis r))
    rw [range_zero,sum_empty,mul_zero,add_zero]
    rw [Nat.cast_pow] at hc
    exact (hc.trans hm).trans_eq (by ring)
  | succ J ih =>
    let R := 2 ^ J * r
    have hR : 1 ≤ R := Nat.mul_pos (by positivity) hr
    have hR2 : 2 ^ (J + 1) * r = 2 * R := by unfold R; ring
    have hrR : r ≤ R := Nat.le_mul_of_pos_left r (by positivity)
    have hsub : tile 0 (16 * R) ⊆ tile 0 (16 * (2 * R)) := by
      intro z hz'
      obtain ⟨h0,hi⟩ := mem_tile hz'
      refine Fintype.mem_piFinset.mpr fun i => ?_
      by_cases hi0 : i = 0
      · subst i
        simpa using h0
      · rw [ite_eq_right hi0,mem_Icc]
        have := hi i hi0
        omega
    have hfar (z : Site) (hz' : z ∈ tile 0 (16 * (2 * R)) \ tile 0 (16 * R)) :
        g z ≤ 256 * (r : ℝ) ^ 2 / ((16 * R : ℕ) : ℝ) ^ 2 * T (axis R) := by
      obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz'
      have : ∃ i : Fin 3, i ≠ 0 ∧ 16 * R < (z i).natAbs := by
        by_contra! hc
        refine hz2 (Fintype.mem_piFinset.mpr fun i => ?_)
        by_cases hi0 : i = 0
        · subst i
          simpa using hz hz1
        · rw [ite_eq_right hi0,mem_Icc]
          have := hc i hi0
          omega
      obtain ⟨i,hi0,hi⟩ := this
      have hf := h.drop_far (n := 16 * R) (hz hz1) hr (by omega) hi0
        (by rw [Int.abs_eq_natAbs]; exact_mod_cast hi.le)
      rwa [show 16 * R / 16 = R by omega] at hf
    have hc := sum_le_card_nsmul _ g _ hfar
    rw [nsmul_eq_mul] at hc
    have hcard : ((tile 0 (16 * (2 * R)) \ tile 0 (16 * R)).card : ℝ) ≤ (65 * (R : ℝ)) ^ 2 := by
      have h1 := card_le_card (sdiff_subset (s := tile 0 (16 * (2 * R))) (t := tile 0 (16 * R)))
      rw [card_tile] at h1
      exact_mod_cast h1.trans (Nat.pow_le_pow_left (show 2 * (16 * (2 * R)) + 1 ≤ 65 * R by omega) 2)
    have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hm := hc.trans (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by positivity) (h.nonneg (axis R))))
    have he : (65 * (R : ℝ)) ^ 2 * (256 * (r : ℝ) ^ 2 / ((16 * R : ℕ) : ℝ) ^ 2 * T (axis R)) =
        4225 * (r : ℝ) ^ 2 * T (axis R) := by
      push_cast
      field_simp
      ring
    rw [he] at hm
    have hs := sum_sdiff (f := g) hsub
    rw [hR2,sum_range_succ,mul_add]
    change ∑ z ∈ tile 0 (16 * R), g z ≤ _ at ih
    change _ ≤ _ + (_ + 4225 * (r : ℝ) ^ 2 * T (axis R))
    linarith only [hs,hm,ih]

end IsReading
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
end
