module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Top tiles of the rounded shell. The cover is deterministic.
A tile belongs to a face only when every site of the tile has room
for the same affine continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open NonGaussian Height Wave Critical

theorem abs_point (i : Site) (j : Fin 3) : |point i j| ≤ ‖i‖ := by
  change |(i j:ℝ)| ≤ _
  simpa [Int.norm_eq_abs] using norm_le_pi_norm i j

theorem point_step (i j : Site) : ‖point i - point j‖ ≤ 2 * ‖i-j‖ := by
  refine norm_le_of_coord (norm_nonneg _) fun l => ?_
  change |(i l:ℝ) - (j l:ℝ)| ≤ _
  simpa [Int.norm_eq_abs] using norm_le_pi_norm (i-j) l

theorem site_bound {i : Site} {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, |point i j| ≤ r) :
    ‖i‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun j => ?_
  simpa [Int.norm_eq_abs] using (show |(i j:ℝ)| ≤ r from h j)

theorem base_lip (s : ℝ) (x y : Space) : |base s x - base s y| ≤ 6 * ‖x-y‖ := by
  rw [base,base,sub_sub_sub_cancel_left,abs_sub_comm,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (Finset.sum_le_sum (g := fun _ => 2 * ‖x-y‖) ?_) ?_)
  · exact fun j _ => (ridge_lip s (x j) (y j)).trans (mul_le_mul_of_nonneg_left
      (abs_coord_le (x-y) j) zero_le_two)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem base_continuous (s : ℝ) : Continuous (base s) := by
  have h : LipschitzWith 6 (base s) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,dist_eq_norm]
    simpa using base_lip s x y
  exact h.continuous

variable {s : ℝ} {x y : Space} {i j : Site} {N : ℕ} {b : Face}

theorem base_inner (hs : 0 < s) (hx : ‖i‖ ≤ s) : base s (point i) = s/2 := by
  rw [base,Finset.sum_eq_zero fun j _ => ridge_zero hs ((abs_point i j).trans hx),sub_zero]

theorem base_outer (hs : 0 < s) (hx : 0 ≤ base s x) (j : Fin 3) :
    |x j| ≤ 31*s/20 := by
  have h := Finset.single_le_sum (f := fun j => ridge s (x j))
    (fun j _ => ridge_nonneg hs (x j)) (Finset.mem_univ j)
  unfold base at hx
  linarith only [hx,h,ridge_lower hs (x j)]

theorem choose_face (hs : 0 < s) (hx : base s x < s/8) :
    ∃ b : Face, 9*s/8 ≤ side b * x b.1 := by
  have hu : ∃ j, 9*s/8 ≤ |x j| := by
    by_contra! ha
    have ht : (∑ j, ridge s (x j)) ≤ ∑ _j : Fin 3, s/8 :=
      Finset.sum_le_sum fun j _ => (ridge_upper hs _).trans
        (max_le (by linarith only [ha j]) (by positivity))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    push_cast at ht
    unfold base at hx
    linarith only [hx,ht]
  obtain ⟨j,hj⟩ := hu
  rcases le_total 0 (x j) with h|h
  · exact ⟨(j,true),by simpa [side,abs_of_nonneg h] using hj⟩
  exact ⟨(j,false),by simpa [side,abs_of_nonpos h] using hj⟩

def part (s : ℝ) (N : ℕ) (b : Face) : Set Site :=
  {i | ∀ y, tile N y = tile N i →
    11*s/10 ≤ side b * point y b.1 ∧ ‖y‖ ≤ 8*s/5}

def active (s : ℝ) (N : ℕ) : Set Site := {i | ∃ b, i ∈ part s N b}

theorem part_mem (hi : i ∈ part s N b) :
    11*s/10 ≤ side b * point i b.1 ∧ ‖i‖ ≤ 8*s/5 :=
  hi i rfl

theorem part_congr (h : tile N i = tile N j) :
    i ∈ part s N b ↔ j ∈ part s N b := by
  simp only [part,Set.mem_ofPred_eq,h]

theorem active_congr (h : tile N i = tile N j) :
    i ∈ active s N ↔ j ∈ active s N := by
  exact exists_congr fun _ => part_congr h

theorem signed_lip (b : Face) (x y : Space) :
    side b * x b.1 - side b * y b.1 ≤ ‖x-y‖ := by
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_side,one_mul]
  exact abs_coord_le (x-y) b.1

theorem close (h : tile N i = tile N j) :
    ‖point i - point j‖ ≤ 2*(2:ℝ)^N := by
  have hi := center_near N i
  rw [center_congr h] at hi
  have hj := center_near N j
  rw [norm_sub_rev] at hj
  linarith only [hi,hj,norm_sub_le_norm_sub_add_norm_sub (point i) (center N j) (point j)]

theorem active_of_mem (hs : 0 < s) (hN : 1000 * (2:ℝ)^N ≤ s)
    (h₀ : 0 ≤ base s x) (h₁ : base s x < s/8) (hi : ‖x-point i‖ ≤ 3*(2:ℝ)^N) :
    i ∈ active s N := by
  obtain ⟨b,hb⟩ := choose_face hs h₁
  refine ⟨b,fun y hy => ?_⟩
  have hd : ‖x - point y‖ ≤ 5 * (2:ℝ)^N := by
    linarith only [hi,close hy.symm,norm_sub_le_norm_sub_add_norm_sub x (point i) (point y)]
  refine ⟨by linarith only [hs,hb,hd,hN,signed_lip b x (point y)],site_bound (by positivity) ?_⟩
  intro j
  have hu : |x j - point y j| ≤ ‖x-point y‖ := abs_coord_le (x-point y) j
  have ha := abs_sub_abs_le_abs_sub (point y j) (x j)
  rw [abs_sub_comm] at ha
  linarith only [hs,hu,ha,hd,hN,base_outer hs h₀ j]

theorem part_in (hi : i ∈ part s N b) :
    11*s/10 ≤ ‖i‖ ∧ ‖i‖ ≤ 8*s/5 := by
  refine ⟨(part_mem hi).1.trans ((le_abs_self _).trans ?_), (part_mem hi).2⟩
  rw [abs_mul,abs_side,one_mul]
  exact abs_point i _

theorem part_chart (hs : 0 < s) (hN : 1000 * (2:ℝ)^N ≤ s)
    (hi : i ∈ part s N b) (hx : ‖x - point i‖ ≤ 40*(2:ℝ)^N) :
    chart s b x = base s x := by
  refine chart_eq hs ?_
  rw [norm_sub_rev] at hx
  linarith only [signed_lip b (point i) x,hN,hx,(part_mem hi).1,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
