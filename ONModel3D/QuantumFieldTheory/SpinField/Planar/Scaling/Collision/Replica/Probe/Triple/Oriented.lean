module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge.Weight

/-! Give each additional leg the square root of the common pair bound.
The two legs of any one overlap lie on different sheets. A bound on the
bare response is needed only between oppositely oriented overlaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {v a b : I → ℝ} {hv : 0 ≤ v} {r B : ℝ} {P N : List (Bool × I)} {S : Set I}

theorem oriented_le (h : Frame g v hv a b r P N S) (hB : 0 ≤ B)
    {X : List (Bool × I)} (hlen : X.length ≤ 4) (hS : ∀ x ∈ X, x.2 ∈ S)
    (hD : ∀ x ∈ X, ∀ y ∈ X, x.1 ≠ y.1 → response g 1 x.2 y.2 ≤ B) :
    physical g v (X ++ P) (X.map (fun x => (!x.1, x.2)) ++ N) ≤
      mass g v * fee (P.length + N.length) * load a b P N * (B + r ^ 2) ^ X.length := by
  let c := Real.sqrt (B + r ^ 2)
  have hq := add_nonneg hB (sq_nonneg r)
  have hc : r ≤ c := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hB)
  have he : c * c = B + r ^ 2 := Real.mul_self_sqrt hq
  let L := X.map (fun x => (x, c)) ++ P.map (fun x => (x, a x.2))
  let R := X.map (fun x => ((!x.1, x.2), c)) ++ N.map (fun x => (x, b x.2))
  have ha (x) (hx : x ∈ L) : 0 ≤ x.2 := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact h.hr.trans hc
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact h.ha u.2
  have hb (y) (hy : y ∈ R) : 0 ≤ y.2 := by
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact h.hr.trans hc
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
    exact h.hb u.2
  have hp (x) (hx : x ∈ L) (y) (hy : y ∈ R) :
      response (double g v hv) 1 x.1 y.1 ≤ x.2 * y.2 := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        refine (h.pair u (!z.1, z.2) (hS u hu) (hS z hz)).trans (le_trans ?_ (le_of_eq he.symm))
        refine add_le_add_left ?_ _
        split
        · next e =>
            refine hD u hu z hz fun heq => ?_
            change u.1 = !z.1 at e
            rw [heq] at e
            cases h₁ : z.1 <;> simp [h₁] at e
        exact hB
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (h.target u (hS u hu) z hz).trans (mul_le_mul_of_nonneg_right hc (h.hb z.2))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (h.source u hu (!z.1, z.2) (hS z hz)).trans (mul_le_mul_of_nonneg_left hc (h.ha u.2))
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact h.old _ hu _ hz
  have H := tagged g hv L R ha hb hp
  simp only [L, R, List.map_append, List.map_map, Function.comp_def, List.map_id',
    List.prod_append, List.map_const', List.prod_replicate, List.length_append,
    List.length_map] at H
  have hf : ((X.length + P.length).factorial : ℝ) ≤ fee (P.length + N.length) :=
    (Nat.cast_le.mpr (Nat.factorial_le (by omega :
      X.length + P.length ≤ P.length + N.length + 4))).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
  refine H.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (mass_pos g v).le)
      h.load_nonneg) (pow_nonneg hq X.length)))
  unfold load
  rw [← he, mul_pow]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame
