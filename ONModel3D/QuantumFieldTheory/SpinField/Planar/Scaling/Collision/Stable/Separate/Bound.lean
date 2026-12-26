module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Definition

/-! Pairing estimates for a fixed word. The labels need not belong to
a finite type. Only pairs occurring between the two given lists enter
the estimate, with a separate weight available at each end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

variable {I : Type} {F : Data I}

theorem prod_weights {r : I → ℝ} (hr : 0 ≤ r) (p : List I) : 0 ≤ (p.map r).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact hr i

theorem Result.norm_eq (h : Result F) (p n : List I) : ‖F p n‖ = (F p n).re := by
  refine (congrArg norm (h.symmetric.real p n)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg p n)]

/-- Each step pairs the first positive label with one available
negative occurrence. All multiplicities are retained. -/
theorem Result.weighted_bound (h : Result F) (p n : List I) (r s : I → ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : ∀ a ∈ p, ∀ b ∈ n, (F [a] [b]).re ≤ r a * s b) :
    ‖F p n‖ ≤ (p.length.factorial : ℝ) * (p.map r).prod * (n.map s).prod := by
  by_cases hlen : p.length = n.length
  · rw [h.norm_eq]
    induction p generalizing n with
    | nil =>
      obtain rfl := List.length_eq_zero_iff.mp hlen.symm
      simp [h.vacuum]
    | cons a p ih =>
      rw [List.length_cons] at hlen
      let C := (p.length.factorial : ℝ) * (r a * (p.map r).prod) * (n.map s).prod
      refine (h.remove a p n).trans ((Finset.sum_le_sum
        (s := Finset.univ) (g := fun _ : Fin n.length => C) ?_).trans_eq ?_)
      · intro i _
        have hi := ih (n.eraseIdx i.val)
          (fun u hu v hv => hp u (List.mem_cons_of_mem a hu) v (List.eraseIdx_subset hv))
          (by rw [List.length_eraseIdx_of_lt i.isLt,← hlen,Nat.add_sub_cancel])
        have hh : (n.map s).prod = s (n.get i) * ((n.eraseIdx i.val).map s).prod :=
          ((List.getElem_cons_eraseIdx_perm i.isLt).map s).prod_eq.symm
        refine (mul_le_mul (hp a List.mem_cons_self _ (n.get_mem i)) hi
          (h.nonneg _ _) (mul_nonneg (hr a) (hs _))).trans_eq ?_
        unfold C
        rw [hh]
        ring
      · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← hlen,
          List.length_cons,List.map_cons,List.prod_cons,Nat.factorial_succ,Nat.cast_mul]
        unfold C
        ring
  · rw [h.symmetric.neutral _ _ hlen,norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (prod_weights hr p)) (prod_weights hs n)

/-- A separate row bound for each of the positive labels. -/
theorem Result.row_bound (h : Result F) (p n : List I) (r : I → ℝ) (hr : 0 ≤ r)
    (hp : ∀ a ∈ p, ∀ b ∈ n, (F [a] [b]).re ≤ r a) :
    ‖F p n‖ ≤ (p.length.factorial : ℝ) * (p.map r).prod := by
  simpa only [List.map_const',List.prod_replicate,one_pow,mul_one] using
    h.weighted_bound p n r (fun _ => 1) hr (fun _ => zero_le_one)
      (fun a ha b hb => by simpa only [mul_one] using hp a ha b hb)

theorem Result.bound (h : Result F) (p n : List I) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ a ∈ p, ∀ b ∈ n, (F [a] [b]).re ≤ C) :
    ‖F p n‖ ≤ (p.length.factorial : ℝ) * C ^ p.length := by
  simpa only [List.map_const',List.prod_replicate] using
    h.row_bound p n (fun _ => C) (fun _ => hC) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
