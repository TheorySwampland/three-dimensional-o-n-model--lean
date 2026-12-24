module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Factor

/-! The word without the radius at one site, and the radius integrals at the
neighbours of this site, uniform-phase-diagram/arm/diagonal.md, (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

theorem self_not_near (hB : Coupling B) (i : V) : i ∉ near B g i := fun h =>
  (Finset.mem_filter.mp h).2.2 (hB.loop i)

theorem leave_ring (hB : Coupling B) (i x : V) : leave (mark (ring B g i)) x =
    if x = i then (near B g i).card else mark (near B g i) x := by
  have hi := self_not_near (g := g) hB i
  rw [leave]
  simp only [mark, mem_ring]
  split_ifs with h1 h2
  · subst h1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
    simp [hi]
  · rw [Finset.sum_eq_single i]
    · simp [h1, h2]
    · intro y _ hy
      simp [h1, hy]
    · exact fun h => (h (Finset.mem_univ i)).elim
  · refine Finset.sum_eq_zero fun y _ => ?_
    simp [h1, h2]

/-- The word without the radius at `i`. -/
def outer (i : V) (t : V × V → ℕ) : Word V :=
  (∏ x ∈ Finset.univ.erase i, rad x ^ leave t x) * ∏ p, move p.1 p.2 ^ t p

theorem powers_outer (i : V) (t : V × V → ℕ) :
    powers (leave t) t = rad i ^ leave t i * outer i t := by
  rw [powers, outer, ← mul_assoc]
  congr 1
  exact (Finset.mul_prod_erase Finset.univ (fun x => rad x ^ leave t x) (Finset.mem_univ i)).symm

theorem remain_outer (hB : Coupling B) (i : V) (t : V × V → ℕ) :
    remain B g (t + mark (ring B g i)) {i} = (∏ y ∈ near B g i, rad y) *
      (rad i ^ (leave t i + (near B g i).card - 1) * outer i t) := by
  have hr : rings B g {i} = ring B g i := Finset.singleton_biUnion
  have h1 : t + mark (ring B g i) - mark (ring B g i) = t := by
    funext p
    simp
  have h2 (x : V) : leave (t + mark (ring B g i)) x = leave t x +
      if x = i then (near B g i).card else mark (near B g i) x := by
    rw [← leave_ring hB, leave, leave, leave, ← Finset.sum_add_distrib]
    rfl
  have h3 : (∏ y ∈ near B g i, rad y : Word V) =
      ∏ x ∈ Finset.univ.erase i, rad x ^ mark (near B g i) x := by
    simp only [mark, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem]
    refine Finset.prod_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    rw [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun h => ⟨⟨fun hx => self_not_near hB i (hx ▸ h), Finset.mem_univ x⟩, h⟩, fun h => h.2⟩
  rw [remain, hr, h1, powers, outer, h3]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun x => rad x ^ (leave (t + mark (ring B g i)) - mark {i}) x) (Finset.mem_univ i)]
  have h4 : (leave (t + mark (ring B g i)) - mark {i}) i = leave t i + (near B g i).card - 1 := by
    simp [mark, h2]
  have h5 : (∏ x ∈ Finset.univ.erase i,
      rad x ^ (leave (t + mark (ring B g i)) - mark {i}) x : Word V) =
        (∏ x ∈ Finset.univ.erase i, rad x ^ mark (near B g i) x) *
          ∏ x ∈ Finset.univ.erase i, rad x ^ leave t x := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx' := Finset.ne_of_mem_erase hx
    rw [← pow_add]
    congr 1
    rw [Pi.sub_apply, h2, ite_eq_right hx']
    simp only [mark, Finset.mem_singleton, hx', ite_false, Nat.sub_zero]
    exact Nat.add_comm _ _
  rw [h4, h5]
  ring

theorem outer_mem_mono (i : V) (t : V × V → ℕ) : outer i t ∈ monoCone V :=
  mul_mem (prod_mem fun x _ => pow_mem (rad_mem_mono x) _)
    (prod_mem fun p _ => pow_mem (move_mem_mono p.1 p.2) _)

/-- Changing the radius at `i` commutes with the word without this radius. -/
theorem act_outer_freeze (i : V) (t : V × V → ℕ) (u : ℝ) (φ F : Field V)
    (hφ : ∀ x, x ≠ i → FreeOf x φ) (hr : ∀ r r', φ r = φ r') :
    act (outer i t) (φ * freeze i u 0 F) = φ * freeze i u 0 (act (outer i t) F) := by
  let M : Submonoid (Word V) :=
    { carrier := {p | ∀ F, act p (φ * freeze i u 0 F) = φ * freeze i u 0 (act p F)}
      mul_mem' := fun {p q} hp hq F => by rw [act_mul, hq, hp, act_mul]
      one_mem' := fun F => by
        rw [map_one]
        rfl }
  have h1 : ∀ x ≠ i, rad x ∈ M := fun x hx F => by
    rw [act_rad_mul (hφ x hx), act_rad, act_rad]
    congr 1
    funext r
    ext R
    change ∫ s in (0 : ℝ)..R x, s * F (r + 0) (update (update R x s) i (update R x s i * u)) =
      ∫ s in (0 : ℝ)..update R i (R i * u) x, s * F (r + 0) (update (update R i (R i * u)) x s)
    rw [update_of_ne hx]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [update_of_ne hx.symm, update_comm hx]
  have h2 : ∀ x y, move x y ∈ M := fun x y F => by
    rw [act_move_mul hr]
    congr 1
    funext r
    rw [act_move]
    ext R
    rw [freeze_apply, act_move, ContinuousMap.add_apply, ContinuousMap.add_apply, freeze_apply,
      freeze_apply, add_right_comm]
  have h3 : outer i t ∈ M :=
    M.mul_mem (M.prod_mem fun x hx => M.pow_mem (h1 x (Finset.ne_of_mem_erase hx)) _)
      (M.prod_mem fun p _ => M.pow_mem (h2 p.1 p.2) _)
  exact h3 F

omit [Fintype V] in
/-- One radius integral at each neighbour. -/
theorem act_near_ge {F : Field V} (hF : IsPos F) (hM : IsMono F) (Y : Finset V) (r : V → ℤ)
    {R : V → ℝ} (hR : R ∈ box V) (h1 : ∀ y ∈ Y, R y = 1) :
    (3 / 8) ^ Y.card * F r (Y.piecewise (fun _ => 1 / 2) R) ≤ act (∏ y ∈ Y, rad y) F r R := by
  induction Y using Finset.induction_on generalizing R with
  | empty => simp
  | insert y Y hy ih =>
    let G := act (∏ y ∈ Y, rad y) F
    have hG : IsPos G ∧ IsMono G := (monoCone V).prod_mem (fun x _ => rad_mem_mono x) F hF hM
    have hy1 : R y = 1 := h1 y (Finset.mem_insert_self _ _)
    have hh : update R y (1 / 2) ∈ box V := update_box hR y ⟨by norm_num, by norm_num⟩
    have h2 := ih hh fun x hx => by
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      rw [update_of_ne hxy]
      exact h1 x (Finset.mem_insert_of_mem hx)
    have h3 : Y.piecewise (fun _ => (1 / 2 : ℝ)) (update R y (1 / 2)) =
        (insert y Y).piecewise (fun _ => 1 / 2) R := by
      funext x
      by_cases hx : x ∈ Y
      · simp [hx]
      · by_cases hxy : x = y
        · subst hxy
          simp [hx]
        · simp [hx, hxy]
    rw [h3] at h2
    have h4 := rad_pow_ge hG.1 y (r := r) hR (a := 1 / 2) (c := G r (update R y (1 / 2)))
      (by norm_num) (fun s hs hs1 => hG.2 r _ hh _
        (update_box hR y ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs, hs1.trans (hR y).2⟩)
          (update_le_update_iff.mpr ⟨hs, fun _ _ => le_rfl⟩)) 1 1 (by norm_num) hy1.ge
    rw [show update R y 1 = R by rw [← hy1, update_eq_self]] at h4
    rw [Finset.prod_insert hy, act_mul, Finset.card_insert_of_notMem hy, pow_succ]
    rw [pow_one, pow_one] at h4
    refine le_trans ?_ h4
    have h5 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3 / 8)
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · ring
    · change 3 / 8 * G r (update R y (1 / 2)) = _
      norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
