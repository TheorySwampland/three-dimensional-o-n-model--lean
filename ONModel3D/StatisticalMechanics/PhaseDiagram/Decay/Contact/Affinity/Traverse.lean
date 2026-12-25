module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Alternate

/-! The difference of two superposed tables with one active slot is a sum over the paths of
distinct slots, plateau/affinity.md (5), for fixed vectors and pair tensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity


variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {B : (ι → κ) → (ι → κ) → ℂ} {Q : ι → ι → κ → κ → ℂ} {x y : ι → κ → ℂ}

/-- The two tables with the slot `k` removed on one side, read with the kernel `z`. -/
def defect (B : (ι → κ) → (ι → κ) → ℂ) (Q : ι → ι → κ → κ → ℂ) (x y : ι → κ → ℂ) (k : ι)
    (T : Finset ι) (z : (ι → κ) → (ι → κ) → ℂ) : ℂ :=
  form B fun α β => z α β * (tensor Q x T α * tensor Q y (insert k T) β -
    tensor Q x (insert k T) (mix {k} α β) * tensor Q y T β)

theorem form_congr {Z Z' : (ι → κ) → (ι → κ) → ℂ} (h : ∀ α β, Z α β = Z' α β) :
    form B Z = form B Z' := by
  rw [show Z = Z' from funext fun α => funext fun β => h α β]

theorem form_sub (Z Z' : (ι → κ) → (ι → κ) → ℂ) :
    form B (fun α β => Z α β - Z' α β) = form B Z - form B Z' := by
  simp only [form, mul_sub, Finset.sum_sub_distrib]

theorem form_add_sum (T : Finset ι) (Z : (ι → κ) → (ι → κ) → ℂ)
    (Y : ι → (ι → κ) → (ι → κ) → ℂ) :
    form B (fun α β => Z α β + ∑ j ∈ T, Y j α β) = form B Z + ∑ j ∈ T, form B (Y j) := by
  simp only [form, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := T)]

omit [Fintype ι] [Fintype κ] in
theorem tensor_mix {T : Finset ι} {k : ι} (hk : k ∉ T) (α β : ι → κ) :
    tensor Q x T (mix {k} α β) = tensor Q x T α :=
  tensor_reads T _ _ fun _ hi =>
    mix_not (Finset.mem_singleton.not.mpr (ne_of_mem_of_not_mem hi hk)) _ _

theorem Twist.form_le (hB : Twist B) (X Y : (ι → κ) → ℂ) :
    ‖form B fun α β => X α * Y β‖ ≤ √(∑ α, ‖X α‖ ^ 2) * √(∑ β, ‖Y β‖ ^ 2) := hB.bound X Y

theorem defect_eq (hB : Twist B) (hQ : ∀ i j c d, Q i j c d = Q j i d c) {O T : Finset ι} {k : ι}
    {z : (ι → κ) → (ι → κ) → ℂ} (hk : k ∉ T) (hd : ∀ j ∈ T, j ∉ insert k O)
    (h1 : ∀ β, Reads (insert k O) fun α => z α β) (h2 : ∀ α, Reads (insert k O) (z α)) :
    defect B Q x y k T z =
      form B (fun α β => z α β * ((y k (β k) - x k (β k)) * (tensor Q x T α * tensor Q y T β))) -
        ∑ j ∈ T, defect B Q x y j (T.erase j) fun α β => z α β * Q k j (β k) (α j) := by
  have hz : ∀ j ∈ T, ∀ α β α' β' : ι → κ, z (mix {j} α α') (mix {j} β β') = z α β := by
    intro j hj α β α' β'
    have hm : ∀ γ γ' : ι → κ, ∀ i ∈ insert k O, mix {j} γ γ' i = γ i := fun γ γ' i hi =>
      mix_not (Finset.mem_singleton.not.mpr (ne_of_mem_of_not_mem hi (hd j hj))) _ _
    exact (h1 _ _ _ (hm α α')).trans (h2 _ _ _ (hm β β'))
  have hs (j : ι) (hj : j ∈ T) :
      form B (fun α β => z α β * (Q k j (β k) (β j) * (tensor Q x T α * tensor Q y (T.erase j) β)))
        = form B fun α β => z α β * Q k j (β k) (α j) *
          (tensor Q x T (mix {j} α β) * tensor Q y (T.erase j) β) := by
    rw [← hB.form_swap {j}]
    refine form_congr fun α β => ?_
    have hkj : k ∉ ({j} : Finset ι) := 
      Finset.mem_singleton.not.mpr (ne_of_mem_of_not_mem hj hk).symm
    rw [hz j hj, mix_not hkj, mix_mem (Finset.mem_singleton_self j),
      tensor_mix (Finset.notMem_erase j T)]
    ring
  have he : defect B Q x y k T z = form B fun α β =>
      z α β * ((y k (β k) - x k (β k)) * (tensor Q x T α * tensor Q y T β)) +
        ∑ j ∈ T, (z α β * (Q k j (β k) (β j) * (tensor Q x T α * tensor Q y (T.erase j) β)) -
          z α β * Q k j (β k) (α j) * (tensor Q x (T.erase j) α * tensor Q y T β)) := by
    refine form_congr fun α β => ?_
    have h3 : (∑ j ∈ T, Q k j (mix {k} α β k) (mix {k} α β j) *
        tensor Q x (T.erase j) (mix {k} α β)) =
        ∑ j ∈ T, Q k j (β k) (α j) * tensor Q x (T.erase j) α := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mix_mem (Finset.mem_singleton_self k), tensor_mix fun hh => hk (Finset.mem_of_mem_erase hh),
        mix_not (Finset.mem_singleton.not.mpr (ne_of_mem_of_not_mem hj hk))]
    rw [tensor_insert hQ hk, tensor_insert hQ hk, h3, tensor_mix hk,
      mix_mem (Finset.mem_singleton_self k), Finset.sum_sub_distrib]
    have h4 : (∑ j ∈ T, z α β * (Q k j (β k) (β j) *
        (tensor Q x T α * tensor Q y (T.erase j) β))) =
        z α β * (tensor Q x T α * ∑ j ∈ T, Q k j (β k) (β j) * tensor Q y (T.erase j) β) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h5 : (∑ j ∈ T, z α β * Q k j (β k) (α j) * (tensor Q x (T.erase j) α * tensor Q y T β)) =
        z α β * ((∑ j ∈ T, Q k j (β k) (α j) * tensor Q x (T.erase j) α) * tensor Q y T β) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, h5]
    ring
  rw [he, form_add_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [form_sub, hs j hj, ← form_sub]
  have hn (Z : (ι → κ) → (ι → κ) → ℂ) : -form B Z = form B fun α β => -Z α β := by
    simp only [form, mul_neg, Finset.sum_neg_distrib]
  rw [defect, hn]
  refine form_congr fun α β => ?_
  rw [Finset.insert_erase hj]
  ring

variable [DecidableEq κ] [Nonempty κ] {C : ι → ι → ℝ} {u : ι → ℝ} {e : κ → ℂ} {δ : ℝ}

/-- The geometric mean of the squared norms of the two tables. -/
def level (Q : ι → ι → κ → κ → ℂ) (x y : ι → κ → ℂ) (T : Finset ι) : ℝ :=
  √(size T (tensor Q x T) * size T (tensor Q y T))

theorem norm_lead (hB : Twist B) {O T : Finset ι} {k : ι} {c : ℝ} (hc : 0 ≤ c)
    {z : (ι → κ) → (ι → κ) → ℂ} (hk : k ∉ T) (hO : k ∉ O) (hd : Disjoint O T)
    (hU : insert k O ∪ T = Finset.univ) (hz : Good O k c z)
    (he : ∑ c, ‖e c‖ ^ 2 = 1) :
    ‖form B fun α β => z α β * (e (β k) * (tensor Q x T α * tensor Q y T β))‖ ≤
      c * level Q x y T := by
  obtain ⟨W, f, g, hW, hf, hg, hs, hh⟩ := hz.split
  have hkW : k ∉ W := fun h => hO (hW h)
  have ht (w : ι → κ → ℂ) (α β : ι → κ) : tensor Q w T (mix W α β) = tensor Q w T α :=
    tensor_reads T _ _ fun i hi => mix_not (fun h => Finset.disjoint_left.mp hd (hW h) hi) _ _
  rw [← hB.form_swap W, form_congr (Z' := fun α β => (f α * tensor Q x T α) *
    (g β * (e (β k) * tensor Q y T β))) fun α β => by
      rw [hh, mix_not hkW, ht, ht]
      ring]
  refine (hB.form_le (fun α => f α * tensor Q x T α)
    fun β => g β * (e (β k) * tensor Q y T β)).trans ?_
  have hr : Reads {k} fun α : ι → κ => e (α k) := fun α β h => by
    simp only [h k (Finset.mem_singleton_self k)]
  have h1 : Disjoint (insert k O) T := Finset.disjoint_insert_left.mpr ⟨hk, hd⟩
  have h2 : Disjoint {k} T := Finset.disjoint_singleton_left.mpr hk
  have h3 : Disjoint O ({k} ∪ T) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_singleton_right.mpr hO, hd⟩
  have h4 : O ∪ ({k} ∪ T) = Finset.univ := by
    rw [← hU]
    ext i
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have h5 : Reads ({k} ∪ T) fun α => e (α k) * tensor Q y T α :=
    (hr.mono Finset.subset_union_left).mul ((tensor_reads T).mono Finset.subset_union_right)
  rw [← size_univ, ← size_univ, ← hU, size_mul h1 hf (tensor_reads T), hU, ← h4,
    size_mul h3 hg h5, size_mul h2 hr (tensor_reads T), size_single, he, one_mul,
    ← Real.sqrt_mul (mul_nonneg (size_nonneg _ _) (size_nonneg _ _)), level,
    show c = √(c ^ 2) from (Real.sqrt_sq hc).symm, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ = (size (insert k O) f * size O g) * (size T (tensor Q x T) * size T (tensor Q y T)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (mul_nonneg (size_nonneg _ _) (size_nonneg _ _))

theorem norm_defect_le (hB : Twist B) (hQ : ∀ i j c d, Q i j c d = Q j i d c)
    (hC : ∀ i j, 0 ≤ C i j) (hq : ∀ i j, i ≠ j → ∑ c, ∑ d, ‖Q i j c d‖ ^ 2 ≤ C i j ^ 2)
    (hu : ∀ k, 0 ≤ u k) (he : ∑ c, ‖e c‖ ^ 2 = 1)
    (hx : ∀ k c, y k c - x k c = ((-δ * u k : ℝ) : ℂ) * e c) : ∀ (n : ℕ) (T : Finset ι), T.card = n →
    ∀ (O : Finset ι) (k : ι) (c : ℝ) (z : (ι → κ) → (ι → κ) → ℂ), 0 ≤ c → k ∉ T → k ∉ O →
      Disjoint O T → insert k O ∪ T = Finset.univ → Good O k c z →
      ‖defect B Q x y k T z‖ ≤ c * (|δ| * route C u (level Q x y) k T) := by
  intro n
  induction n with
  | zero =>
    intro T hT O k c z hc hk hO hd hU hz
    obtain rfl := Finset.card_eq_zero.mp hT
    rw [defect_eq hB hQ (O := O) hk (by simp) hz.left hz.right, route_eq]
    simp only [Finset.sum_empty, sub_zero, add_zero]
    rw [form_congr (Z' := fun α β => ((-δ * u k : ℝ) : ℂ) * (z α β * (e (β k) *
      (tensor Q x ∅ α * tensor Q y ∅ β)))) fun α β => by rw [hx]; ring]
    have hm (r : ℂ) (Z : (ι → κ) → (ι → κ) → ℂ) : form B (fun α β => r * Z α β) = r * form B Z := by
      simp only [form, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hu k)]
    calc _ ≤ |δ| * u k * (c * level Q x y ∅) := mul_le_mul_of_nonneg_left
          (norm_lead hB hc hk hO hd hU hz he) (mul_nonneg (abs_nonneg _) (hu k))
      _ = _ := by ring
  | succ n ih =>
    intro T hT O k c z hc hk hO hd hU hz
    have hj : ∀ j ∈ T, j ∉ insert k O := fun j hj hh => by
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hk hj
      · exact Finset.disjoint_left.mp hd hh hj
    rw [defect_eq hB hQ (O := O) hk hj hz.left hz.right, route_eq]
    have hm (r : ℂ) (Z : (ι → κ) → (ι → κ) → ℂ) : form B (fun α β => r * Z α β) = r * form B Z := by
      simp only [form, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [form_congr (Z' := fun α β => ((-δ * u k : ℝ) : ℂ) * (z α β * (e (β k) *
      (tensor Q x T α * tensor Q y T β)))) fun α β => by rw [hx]; ring, hm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hu k)]
    have h1 := mul_le_mul_of_nonneg_left (norm_lead (Q := Q) (x := x) (y := y) hB hc hk hO hd hU hz he)
      (mul_nonneg (abs_nonneg δ) (hu k))
    have h2 : ‖∑ j ∈ T, defect B Q x y j (T.erase j) fun α β => z α β * Q k j (β k) (α j)‖ ≤
        ∑ j ∈ T, c * C k j * (|δ| * route C u (level Q x y) j (T.erase j)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hjT => ?_)
      refine ih _ (by rw [Finset.card_erase_of_mem hjT, hT, Nat.add_sub_cancel]) (insert k O) j _ _
        (mul_nonneg hc (hC k j)) (Finset.notMem_erase j T) (hj j hjT) ?_ ?_
        (hz.step hO (hj j hjT) (hq k j fun hh => hk (hh ▸ hjT)))
      · exact Finset.disjoint_insert_left.mpr ⟨fun hh => hk (Finset.mem_of_mem_erase hh),
          Finset.disjoint_of_subset_right (Finset.erase_subset j T) hd⟩
      · rw [← hU]
        ext i
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hij : i = j
        · subst hij; simp [hjT]
        · simp [hij]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
