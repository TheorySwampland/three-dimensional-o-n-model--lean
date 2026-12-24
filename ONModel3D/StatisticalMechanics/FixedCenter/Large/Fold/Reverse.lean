module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Skew

/-! The bonds of the skew quotient in the folded chart,
continuity/fold-spectrum.md, sections 1 and 3. In a reversed cell the bonds of
the first two directions are exchanged and carry the mirrored wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram

variable {n m K : ℕ} [NeZero n] [NeZero (2 * m * K)] [NeZero (m * K)]

omit [NeZero n] [NeZero (2 * m * K)] [NeZero (m * K)] in
theorem dvd_cell (hn : 2 * m * K ∣ n) : ((m * K : ℕ) : ℤ) ∣ n :=
  Int.natCast_dvd_natCast.mpr ((Dvd.intro_left 2 (by ring)).trans hn)

theorem skewChart_add_zero_of_even (hK : 0 < K) (hn : 2 * m * K ∣ n) (c : ℕ)
    (k : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) (he : Even ((k : ℕ) / K)) :
    skewChart hn c (k, b) + skewMap n (m * K) (2 * m * K) (Pi.single 0 1) =
      skewChart hn c (k + 1, (b.1 + 1, b.2)) := by
  obtain ⟨u, hu⟩ := val_add_one b.1
  obtain ⟨w, hk, hs⟩ := layer_add_one hK k
  obtain ⟨a, ha⟩ := dvd_cell hn
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [point, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), hu, hk, hs, shift_succ hK,
      ite_eq_left he]
    push_cast
  · exact ⟨w - a * u, by push_cast at ha ⊢; linear_combination -u * ha⟩
  · exact ⟨-u, by ring⟩
  · exact ⟨0, by ring⟩

theorem skewChart_add_one_of_even (hK : 0 < K) (hn : 2 * m * K ∣ n) (c : ℕ)
    (k : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) (he : Even ((k : ℕ) / K)) :
    skewChart hn c (k, b) + skewMap n (m * K) (2 * m * K) (Pi.single 1 1) =
      skewChart hn c (k + 1, b) := by
  obtain ⟨w, hk, hs⟩ := layer_add_one hK k
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [point, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide), hk, hs, shift_succ hK, ite_eq_left he]
    push_cast
  · exact ⟨w, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩

theorem skewChart_add_zero_of_odd (hK : 0 < K) (hn : 2 * m * K ∣ n) (c : ℕ)
    (k : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) (he : ¬Even ((k : ℕ) / K)) :
    skewChart hn c (k, b) + skewMap n (m * K) (2 * m * K) (Pi.single 0 1) =
      skewChart hn c (k + 1, b) := by
  obtain ⟨w, hk, hs⟩ := layer_add_one hK k
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [point, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), hk, hs, shift_succ hK, ite_eq_right he]
    push_cast
  · exact ⟨w, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩

theorem skewChart_add_one_of_odd (hK : 0 < K) (hn : 2 * m * K ∣ n) (c : ℕ)
    (k : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) (he : ¬Even ((k : ℕ) / K)) :
    skewChart hn c (k, (b.1 + 1, b.2)) + skewMap n (m * K) (2 * m * K) (Pi.single 1 1) =
      skewChart hn c (k + 1, b) := by
  obtain ⟨u, hu⟩ := val_add_one b.1
  obtain ⟨w, hk, hs⟩ := layer_add_one hK k
  obtain ⟨a, ha⟩ := dvd_cell hn
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [point, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide), hu, hk, hs, shift_succ hK,
      ite_eq_right he]
    push_cast
  · exact ⟨w + a * u, by push_cast at ha ⊢; linear_combination u * ha⟩
  · exact ⟨u, by ring⟩
  · exact ⟨0, by ring⟩

theorem skewChart_add_two (hn : 2 * m * K ∣ n) (c : ℕ)
    (k : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) :
    skewChart hn c (k, b) + skewMap n (m * K) (2 * m * K) (Pi.single 2 1) =
      skewChart hn c (k, (b.1, b.2 + 1)) := by
  obtain ⟨u, hu⟩ := val_add_one b.2
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [point, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide), hu]
    push_cast
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨-u, by ring⟩

variable {L L' : ℕ}

theorem alternating_point (hK : 0 < K) (c k y z : ℕ) (d : Fin 3) :
    alternating L L' K (point K c k y z, d) = if Even (k / K) then
        (if d = 0 then square L ((c * K + k % K : ℕ) - y) * square L' z else 0)
      else (if d = 1 then square L ((c * K + K - k % K : ℕ) - y) * square L' z else 0) := by
  have hs : (point K c k y z) 0 + (point K c k y z) 1 = (k : ℤ) := by
    simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd : ((k : ℤ) / (K : ℤ)) = ((k / K : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  have hq : k / K * K + k % K = k := Nat.div_add_mod' k K
  have hr : k % K < K := Nat.mod_lt _ hK
  have hh : ((k / K : ℕ) : ℤ) / 2 = ((k / K / 2 : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  simp only [alternating, hs, hd, Int.even_natCast, hh]
  by_cases he : Even (k / K)
  · obtain ⟨q, hq2⟩ := he.two_dvd
    simp only [he, ite_true]
    refine if_congr Iff.rfl ?_ rfl
    simp only [point, shift, he, ite_true, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val, add_zero]
    congr 2
    have h2 : k / K / 2 = q := by omega
    rw [hq2] at hq
    have hq' : (2 * q * K + (k % K : ℕ) : ℤ) = k := by exact_mod_cast hq
    rw [h2]
    push_cast
    push_cast at hq'
    linear_combination -hq'
  · simp only [he, ite_false]
    refine if_congr Iff.rfl ?_ rfl
    simp only [point, shift, he, ite_false, Matrix.cons_val_zero, Matrix.cons_val]
    congr 2
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

theorem table_even (hK : 0 < K) (hn : 2 * m * K ∣ n) (hL : 2 * L ∣ n) (hL' : 2 * L' ∣ 2 * m * K)
    (c : ℕ) (k : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) (he : Even ((k : ℕ) / K))
    (t : ℝ) (d : Fin 3) :
    t * descend (skewMap n (m * K) (2 * m * K)) (alternating L L' K) (skewChart hn c (k, b), d) =
      if d = 0 then content L L' t ((c * K + (k : ℕ) % K : ℕ) : ℤ) b else 0 := by
  have h := descend_alternating (L := L) (L' := L') hK (Dvd.intro_left m rfl)
    ((Dvd.intro_left 2 (by ring)).trans hn : m * K ∣ n) hL hL'
    (point K c k b.1.val b.2.val) d
  refine (congrArg (t * ·) h).trans ?_
  rw [alternating_point hK, ite_eq_left he, mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [content]
  ring

theorem table_odd (hK : 0 < K) (hn : 2 * m * K ∣ n) (hL : 2 * L ∣ n) (hL' : 2 * L' ∣ 2 * m * K)
    (c : ℕ) (k : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) (he : ¬Even ((k : ℕ) / K))
    (t : ℝ) (d : Fin 3) :
    t * descend (skewMap n (m * K) (2 * m * K)) (alternating L L' K)
        (skewChart hn c (k, (b.1 + 1, b.2)), d) =
      if d = 1 then content L L' t ((c * K + (K - 1 - (k : ℕ) % K) : ℕ) : ℤ) b else 0 := by
  have h := descend_alternating (L := L) (L' := L') hK (Dvd.intro_left m rfl)
    ((Dvd.intro_left 2 (by ring)).trans hn : m * K ∣ n) hL hL'
    (point K c k (b.1 + 1).val b.2.val) d
  refine (congrArg (t * ·) h).trans ?_
  rw [alternating_point hK, ite_eq_right he, mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  obtain ⟨u, hu⟩ := val_add_one b.1
  have hr : (k : ℕ) % K < K := Nat.mod_lt _ hK
  have hs : square L (((c * K + K - (k : ℕ) % K : ℕ) : ℤ) - (b.1 + 1).val) =
      square L (((c * K + (K - 1 - (k : ℕ) % K) : ℕ) : ℤ) - b.1.val) := by
    apply square_eq_of_dvd
    refine (Int.natCast_dvd_natCast.mpr hL).trans ⟨-u, ?_⟩
    rw [hu, show c * K + K - (k : ℕ) % K = c * K + (K - 1 - (k : ℕ) % K) + 1 by omega]
    push_cast
    ring
  rw [hs, content]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
