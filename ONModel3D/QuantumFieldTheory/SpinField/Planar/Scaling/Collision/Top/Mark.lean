module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Definition

/-! For a marked label, the other partners can come from either of the
two blocks. Each replacement still gives a word in the same constant table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open List (replicate)

variable {I J : Type} {F : Stable.Data I} {d : ℕ} {x y z l p : I} {b B : ℝ}

/-- Read a constant labelled table on any word supported in its image. -/
theorem constant_of_range (u : J → I) {n r : List I} {c : ℂ}
    (hc : ∀ v : Fin d → J, F (List.ofFn (u ∘ v)) n = c)
    (hl : r.length = d) (hr : ∀ t ∈ r, t ∈ Set.range u) : F r n = c := by
  subst d
  choose v hv using fun i : Fin r.length => hr _ (r.get_mem i)
  have he : u ∘ v = r.get := funext hv
  simpa only [he,List.ofFn_get] using hc v

/-- No distinctness of the three labels is required. -/
theorem constant_three {n r : List I} {c : ℂ}
    (hc : ∀ u : Fin d → Fin 3, F (List.ofFn (![x,y,z] ∘ u)) n = c)
    (hl : r.length = d) (hr : ∀ t ∈ r, t = x ∨ t = y ∨ t = z) : F r n = c := by
  refine constant_of_range ![x,y,z] hc hl ?_
  intro t ht
  rcases hr t ht with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

/-- The bound on individual edges is needed only on the unmarked word. -/
theorem Edge.constant_bound {r n : List I} {S : I → Prop} (he : Edge F z l r n)
    (hb : 0 ≤ b) (hc : ∀ q : List I, q.length = d → (∀ t ∈ q, S t) → F q n = (b : ℂ))
    (hl : r.length = d) (hr : ∀ t ∈ r, S t) (hz : S z)
    (hB : ∀ t ∈ r, (F [t] [l]).re ≤ B) :
    |(F (z::r) (l::n)).re - b * (F [z] [l]).re| ≤ (d : ℝ) * b * B := by
  have hs (i : Fin r.length) : F (z::r.eraseIdx i.val) n = (b : ℂ) := by
    refine hc _ ?_ (List.forall_mem_cons.mpr ⟨hz, fun t ht => hr t (List.eraseIdx_subset ht)⟩)
    rw [List.length_cons,List.length_eraseIdx_of_lt i.isLt]
    have := i.isLt
    omega
  rw [Edge,hc r hl hr,Complex.ofReal_re,Removal.mark] at he
  rw [mul_comm b]
  refine he.trans ((Finset.sum_le_sum (g := fun _ : Fin r.length => b * B) ?_).trans_eq ?_)
  · intro i _
    rw [hs i,Complex.ofReal_re,mul_comm]
    exact mul_le_mul_of_nonneg_left (hB _ (r.get_mem i)) hb
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hl,mul_assoc]

theorem marked_bound (h : Stable.Result F) (hb : 0 ≤ b)
    (hc : ∀ u : Fin d → Fin 3, F (List.ofFn (![x,y,z] ∘ u)) (replicate d p) = (b : ℂ))
    (hx : (F [x] [l]).re ≤ B) (hy : (F [y] [l]).re ≤ B) {i : ℕ} (hi : i ≤ d) :
    |marked F (l::replicate d p) x y z d i - b * (F [z] [l]).re| ≤ (d : ℝ) * b * B := by
  let r := replicate i x ++ replicate (d-i) y
  have hl : r.length = d := by
    simp only [r,List.length_append,List.length_replicate]
    omega
  have hr (t : I) (ht : t ∈ r) : t = x ∨ t = y :=
    (List.mem_append.mp ht).imp (fun e => (List.mem_replicate.mp e).2)
      (fun e => (List.mem_replicate.mp e).2)
  rw [marked,h.symmetric.perm List.perm_middle (List.Perm.refl _),List.append_nil]
  refine (h.edge z l r (replicate d p)).constant_bound (S := fun t => t = x ∨ t = y ∨ t = z)
    hb (fun _ => constant_three hc) hl ?_ (.inr (.inr rfl)) ?_
  · exact fun t ht => (hr t ht).imp_right Or.inl
  · intro t ht
    rcases hr t ht with rfl | rfl
    · exact hx
    · exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
