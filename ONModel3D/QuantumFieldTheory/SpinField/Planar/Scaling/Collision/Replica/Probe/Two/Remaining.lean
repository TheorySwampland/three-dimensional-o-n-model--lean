module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Contraction

/-! If the first probe meets an old negative leg, three probe legs
remain. Put the exceptional weight on the single remaining positive
leg. The two negative probes then each cost only r. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {v a b : I → ℝ} {hv : 0 ≤ v} {r G : ℝ} {P N : List (Bool × I)} {S : Set I}
    {i j k l : Bool × I}

private theorem three (h : Frame g v hv a b r P N S)
    (hj : j.2 ∈ S) (hk : k.2 ∈ S) (hl : l.2 ∈ S) (hG : 0 ≤ G)
    (hkl : response (double g v hv) 1 k l ≤ G + r ^ 2)
    (hkj : response (double g v hv) 1 k j ≤ r ^ 2)
    (hr : 0 < r) {M : List (Bool × I)} (hm : M ⊆ N) :
    physical g v (k :: P) (j :: l :: M) ≤ mass g v * ((P.length + 1).factorial : ℝ) *
      load a b P M * (G + r ^ 2) * r := by
  let c := (G + r ^ 2) / r
  have hc : r ≤ c := (le_div_iff₀ hr).mpr (by rw [← sq]; exact le_add_of_nonneg_left hG)
  have he : c * r = G + r ^ 2 := div_mul_cancel₀ _ hr.ne'
  let A := (k, c) :: P.map (fun x => (x, a x.2))
  let B := (j, r) :: (l, r) :: M.map (fun x => (x, b x.2))
  have ha (x) (hx : x ∈ A) : 0 ≤ x.2 := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr.le.trans hc
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact h.ha u.2
  have hb (y) (hy : y ∈ B) : 0 ≤ y.2 := by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hr.le
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hr.le
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
    exact h.hb u.2
  have hp (x) (hx : x ∈ A) (y) (hy : y ∈ B) :
      response (double g v hv) 1 x.1 y.1 ≤ x.2 * y.2 := by
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (hkj.trans (le_add_of_nonneg_left hG)).trans_eq he.symm
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hkl.trans_eq he.symm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      exact (h.target k hk u (hm hu)).trans (mul_le_mul_of_nonneg_right hc (h.hb u.2))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.source u hu j hj
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.source u hu l hl
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact h.old u hu z (hm hz)
  have H := tagged g hv A B ha hb hp
  simp only [A, B, List.map_cons, List.map_map, Function.comp_def, List.map_id',
    List.prod_cons, List.length_cons, List.length_map] at H
  refine H.trans_eq ?_
  unfold load
  rw [← he]
  ac_rfl

private theorem old_partner (h : Frame g v hv a b r P N S)
    (hi : i.2 ∈ S) (hj : j.2 ∈ S) (hk : k.2 ∈ S) (hl : l.2 ∈ S) (hG : 0 ≤ G)
    (hkl : response (double g v hv) 1 k l ≤ G + r ^ 2)
    (hkj : response (double g v hv) 1 k j ≤ r ^ 2) (m : Fin N.length) :
    response (double g v hv) 1 i (N.get m) *
        physical g v (k :: P) (j :: l :: N.eraseIdx m.val) ≤
      mass g v * ((P.length + 1).factorial : ℝ) * load a b P N * (G + r ^ 2) * r ^ 2 := by
  have h₁ := h.target i hi _ (N.get_mem m)
  refine (mul_le_mul_of_nonneg_right h₁ (physical_nonneg g hv _ _)).trans ?_
  rcases h.hr.eq_or_lt with hr | hr
  · simp only [← hr, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  refine (mul_le_mul_of_nonneg_left (h.three hj hk hl hG hkl hkj hr
    (List.eraseIdx_subset (k := m.val))) (mul_nonneg h.hr (h.hb _))).trans_eq ?_
  rw [← load_erase a b P N m, sq]
  ac_rfl

theorem remaining (h : Frame g v hv a b r P N S)
    (hi : i.2 ∈ S) (hj : j.2 ∈ S) (hk : k.2 ∈ S) (hl : l.2 ∈ S) (hG : 0 ≤ G)
    (hkl : response (double g v hv) 1 k l ≤ G + r ^ 2)
    (hkj : response (double g v hv) 1 k j ≤ r ^ 2) :
    Removal.mark (fun y M => response (double g v hv) 1 i y *
      physical g v (k :: P) (j :: l :: M)) N ≤
      mass g v * ((P.length + N.length + 3).factorial : ℝ) * load a b P N *
        (G + r ^ 2) * r ^ 2 := by
  unfold Removal.mark
  refine (Finset.sum_le_card_nsmul _ _ _ (fun m _ => h.old_partner hi hj hk hl hG hkl hkj m)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfac : N.length * (P.length + 1).factorial ≤ (P.length + N.length + 3).factorial := by
    rw [Nat.factorial_succ (P.length + N.length + 2)]
    exact Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
  have H := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hfac) (mass_pos g v).le
  rw [Nat.cast_mul] at H
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right H h.load_nonneg) (add_nonneg hG (sq_nonneg r))) (sq_nonneg r))
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame
