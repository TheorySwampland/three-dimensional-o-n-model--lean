module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Triple.Oriented
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Expansion

/-! Average the separate orientation estimates. A diagonal response
is required only if two different probe positions coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {v a b : I → ℝ} {hv : 0 ≤ v} {r B : ℝ} {P N : List (Bool × I)} {S : Set I}
    {i j k : I}

theorem single_le (h : Frame g v hv a b r P N S) (hi : i ∈ S) :
    |insert g v P N (single i)| ≤ mass g v * fee (P.length + N.length) * load a b P N * r ^ 2 := by
  have hp (c : Bool) :
      physical g v ((c,i) :: P) ((!c,i) :: N) ≤
        mass g v * fee (P.length + N.length) * load a b P N * r ^ 2 := by
    have H := h.oriented_le (X := [(c,i)]) (B := 0) le_rfl (by simp)
      (by simpa using hi) (by simp)
    simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil, zero_add, pow_one] using H
  rw [insert_single, abs_of_nonneg (div_nonneg (add_nonneg
    (physical_nonneg g hv _ _) (physical_nonneg g hv _ _)) zero_le_two)]
  exact (div_le_div_of_nonneg_right (add_le_add (hp true) (hp false)) zero_le_two).trans_eq
    (add_self_div_two _)

theorem triple_le (h : Frame g v hv a b r P N S)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hB : 0 ≤ B)
    (hij : response g 1 i j ≤ B) (hik : response g 1 i k ≤ B) (hjk : response g 1 j k ≤ B) :
    insert g v P N (fun s => single i s * single j s * single k s) ≤
      mass g v * fee (P.length + N.length) * load a b P N * (B + r ^ 2) ^ 3 := by
  have hp (c d e : Bool) :
      physical g v ((c,i) :: (d,j) :: (e,k) :: P) ((!c,i) :: (!d,j) :: (!e,k) :: N) ≤
        mass g v * fee (P.length + N.length) * load a b P N * (B + r ^ 2) ^ 3 := by
    refine h.oriented_le (X := [(c,i), (d,j), (e,k)]) hB (by simp) ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact hi
      · exact hj
      · exact hk
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · exact hij
    · exact hik
    · exact (response_comm g 1 j i).le.trans hij
    · exact (hne rfl).elim
    · exact hjk
    · exact (response_comm g 1 k i).le.trans hik
    · exact (response_comm g 1 k j).le.trans hjk
    · exact (hne rfl).elim
  rw [insert_triple, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ =>
    Finset.sum_le_sum fun e _ => hp c d e).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame
