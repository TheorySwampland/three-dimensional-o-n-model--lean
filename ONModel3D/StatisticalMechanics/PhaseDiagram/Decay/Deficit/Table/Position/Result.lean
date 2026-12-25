module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Energy
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The sum over all positions of the exponential of the rank integral,
positive/rankgraph.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position

open Module
open scoped Finset

variable {ι m : Type} [Fintype ι]


/-- An independent family of rows is completed by coordinates to a full system. -/
theorem exists_complement [DecidableEq ι] (v : m → ι → ℝ) (S : Finset m)
    (hS : LinearIndepOn ℝ v (S : Set m)) : ∃ J : Finset ι, #S + #J = Fintype.card ι ∧
      ∀ u : ι → ℝ, (∀ k ∈ S, ∑ i, v k i * u i = 0) → (∀ i ∈ J, u i = 0) → u = 0 := by
  classical
  let V : m ⊕ ι → ι → ℝ := Sum.elim v fun i => Pi.single i 1
  let s : Set (m ⊕ ι) := Sum.inl '' (S : Set m)
  have hs : LinearIndepOn ℝ V s := by
    refine LinearIndepOn.image_of_comp Sum.inl V ?_
    exact hS
  let b := hs.extend (Set.subset_union_left (t := Set.range Sum.inr))
  have hb : LinearIndepOn ℝ V b := hs.linearIndepOn_extend _
  let J : Finset ι := Finset.univ.filter fun i => Sum.inr i ∈ b
  have hbe : b = ((S.disjSum J : Finset (m ⊕ ι)) : Set (m ⊕ ι)) := by
    ext e
    rcases e with k | i
    · simp only [Finset.mem_coe, Finset.inl_mem_disjSum]
      constructor
      · intro h
        rcases hs.extend_subset _ h with ⟨k', hk', he⟩ | ⟨i, hi⟩
        · exact Sum.inl_injective he ▸ hk'
        · exact absurd hi (by simp)
      · exact fun h => hs.subset_extend _ ⟨k, h, rfl⟩
    · simp [J]
  have hspan : ⊤ ≤ Submodule.span ℝ (V '' b) := by
    rw [hs.span_image_extend_eq_span_image, ← (Pi.basisFun ℝ ι).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, Or.inr ⟨i, rfl⟩, (Pi.basisFun_apply ℝ ι i).symm⟩
  refine ⟨J, ?_, fun u h1 h2 => ?_⟩
  · have h1 : finrank ℝ (Submodule.span ℝ (V '' b)) = #(S.disjSum J) := by
      rw [hbe] at hb ⊢
      rw [Set.image_eq_range]
      exact (finrank_span_eq_card hb).trans (Fintype.card_coe _)
    rw [top_le_iff.mp hspan, finrank_top, finrank_fintype_fun_eq_card, Finset.card_disjSum] at h1
    exact h1.symm
  · have hz : ∀ w : ι → ℝ, w ∈ Submodule.span ℝ (V '' b) → ∑ i, w i * u i = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨e, he, rfl⟩ := hw
        rw [hbe] at he
        rcases e with k | i
        · exact h1 k (by simpa using he)
        · simpa [V, Pi.single_apply] using h2 i (by simpa using he)
      | zero => simp
      | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
      | smul a x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
    ext i
    simpa [Pi.single_apply] using hz (Pi.single i 1) (hspan trivial)

/-- The sum of the weights of one independent subfamily. -/
theorem sum_family_le (ℓ : m → ι → ℤ) (c : m → ℝ) {α K R A : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hA : 2 * (1 + 1/(1-α)) ≤ A) (hA' : 2*K+1 ≤ A) (o : ι → ℤ)
    (X : Finset (ι → ℤ)) (hX : ∀ x ∈ X, ∀ i, |(x i : ℝ) - o i| ≤ K * R) (S : Finset m)
    (hS : LinearIndepOn ℝ (linear ℓ) (S : Set m)) :
    ∑ x ∈ X, ∏ k ∈ S, weight α R (value ℓ c x k) ≤ (A * R) ^ Fintype.card ι := by
  classical
  obtain ⟨J, hcard, hinj⟩ := exists_complement (linear ℓ) S hS
  let B : Finset (m ⊕ ι) := S.disjSum J
  let N : (ι → ℤ) → m ⊕ ι → ℤ := fun x => Sum.elim (fun k => ∑ i, ℓ k i * x i) x
  let P : m ⊕ ι → Finset ℤ := Sum.elim (fun k => rowSet (c k) R) fun i => rowSet (-o i) (K*R)
  let W : m ⊕ ι → ℤ → ℝ := Sum.elim (fun k n => weight α R (n + c k)) fun _ _ => 1
  have hW : ∀ e n, 0 ≤ W e n := by
    rintro (k | i) n
    · exact weight_nonneg hR
    · exact zero_le_one
  have hprod : ∀ x, ∏ k ∈ S, weight α R (value ℓ c x k) = ∏ e : B, W e (N x e) := by
    intro x
    rw [Finset.prod_coe_sort B fun e => W e (N x e), Finset.prod_disjSum]
    simp [W, N, value]
  let X' := X.filter fun x => ∀ k ∈ S, |value ℓ c x k| ≤ R
  have hzero : ∑ x ∈ X, ∏ k ∈ S, weight α R (value ℓ c x k) =
      ∑ x ∈ X', ∏ k ∈ S, weight α R (value ℓ c x k) := by
    refine (Finset.sum_filter_of_ne fun x _ hne k hk => ?_).symm
    by_contra hlt
    exact hne (Finset.prod_eq_zero hk (by rw [weight, ite_eq_right hlt]))
  have hfac : ∀ e ∈ B, ∑ n ∈ P e, W e n ≤ A * R := by
    rintro (k | i) _
    · exact (sum_weight_le h0 h1 hR (c k)).trans (mul_le_mul_of_nonneg_right hA (by linarith))
    · have hKR : 0 ≤ K * R := by positivity
      simp only [W, P, Sum.elim_inr, Finset.sum_const, nsmul_eq_mul, mul_one, rowSet, Int.card_Icc]
      have h : ((⌊K*R - (-(o i:ℝ))⌋ + 1 - ⌈-(K*R) - (-(o i:ℝ))⌉).toNat : ℝ) ≤ 2*(K*R)+1 := by
        have hf := Int.floor_le (K*R - (-(o i:ℝ)))
        have hc := Int.le_ceil (-(K*R) - (-(o i:ℝ)))
        rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max]
        push_cast
        exact max_le (by linarith) (by linarith)
      refine h.trans ?_
      nlinarith
  rw [hzero, Finset.sum_congr rfl fun x _ => hprod x]
  have hmap : ∀ x ∈ X', (fun e : B => N x e) ∈ Fintype.piFinset fun e : B => P e := by
    intro x hx
    obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
    refine Fintype.mem_piFinset.mpr fun e => ?_
    obtain ⟨k | i, he⟩ := e
    · exact mem_rowSet.mpr (hr k (by simpa [B] using he))
    · exact mem_rowSet.mpr (by simpa [N, sub_eq_add_neg] using hX x hx i)
  have hinj' : Set.InjOn (fun x => fun e : B => N x e) (X' : Set (ι → ℤ)) := by
    intro x _ y _ hxy
    have hd : ∀ e ∈ B, N x e = N y e := fun e he => congrFun hxy ⟨e, he⟩
    have hz := hinj (fun i => (x i : ℝ) - y i) (fun k hk => ?_) fun i hi => ?_
    · ext i
      have := congrFun hz i
      simp only [Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this
    · have h := hd (Sum.inl k) (by simpa [B] using hk)
      have h' : ((∑ i, ℓ k i * x i : ℤ) : ℝ) = ((∑ i, ℓ k i * y i : ℤ) : ℝ) := congrArg _ h
      push_cast at h'
      simp only [linear, mul_sub, Finset.sum_sub_distrib, h', sub_self]
    · have h : x i = y i := hd (Sum.inr i) (by simpa [B] using hi)
      simp [h]
  calc ∑ x ∈ X', ∏ e : B, W e (N x e)
      = ∑ y ∈ X'.image fun x => fun e : B => N x e, ∏ e : B, W e (y e) :=
        (Finset.sum_image (f := fun y : B → ℤ => ∏ e : B, W e (y e)) hinj').symm
    _ ≤ ∑ y ∈ Fintype.piFinset fun e : B => P e, ∏ e : B, W e (y e) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) fun y _ _ =>
          Finset.prod_nonneg fun e _ => hW _ _
    _ = ∏ e : B, ∑ n ∈ P e, W e n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _e : B, (A * R) := Finset.prod_le_prod₀ (fun e _ => Finset.sum_nonneg fun n _ => hW _ _)
        fun e _ => hfac e e.2
    _ = (A * R) ^ Fintype.card ι := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_disjSum, hcard]

/-- rankgraph.md (2). The constant depends on the exponent and on the size of the box only.
The table is arbitrary, with integer linear parts and real constants. -/
theorem position_sum {α K : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ι m : Type) [Fintype ι] [Fintype m] (ℓ : m → ι → ℤ) (c : m → ℝ) (o : ι → ℤ) (R : ℝ),
      1 ≤ R → ∀ X : Finset (ι → ℤ), (∀ x ∈ X, ∀ i, |(x i : ℝ) - o i| ≤ K * R) →
        ∑ x ∈ X, Real.exp (α * energy ℓ c R x) ≤
          (C * (1 + Fintype.card m)) ^ Fintype.card ι * R ^ Fintype.card ι := by
  refine ⟨max (2 * (1 + 1/(1-α))) (2*K+1), le_max_of_le_right (by linarith), ?_⟩
  intro ι m _ _ ℓ c o R hR X hX
  classical
  set A := max (2 * (1 + 1/(1-α))) (2*K+1)
  let 𝒮 : Finset (Finset m) := {S : Finset m | LinearIndepOn ℝ (linear ℓ) (S : Set m)}
  have hsmall : #𝒮 ≤ (1 + Fintype.card m) ^ Fintype.card ι := by
    refine (Finset.card_le_card fun S hS => ?_).trans (card_small_le m (Fintype.card ι))
    have h : LinearIndepOn ℝ (linear ℓ) (S : Set m) := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa using LinearIndependent.fintype_card_le_finrank h
  calc ∑ x ∈ X, Real.exp (α * energy ℓ c R x)
      ≤ ∑ x ∈ X, ∑ S ∈ 𝒮, ∏ k ∈ S, weight α R (value ℓ c x k) := by
        refine Finset.sum_le_sum fun x _ => ?_
        obtain ⟨S, hS, hle⟩ := exp_energy_le ℓ c h0 hR x
        exact hle.trans (Finset.single_le_sum (f := fun S => ∏ k ∈ S, weight α R (value ℓ c x k))
          (fun S _ => Finset.prod_nonneg fun k _ => weight_nonneg hR)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩))
    _ = ∑ S ∈ 𝒮, ∑ x ∈ X, ∏ k ∈ S, weight α R (value ℓ c x k) := Finset.sum_comm
    _ ≤ #𝒮 • (A * R) ^ Fintype.card ι := Finset.sum_le_card_nsmul _ _ _ fun S hS =>
        sum_family_le ℓ c h0 h1 hK hR (le_max_left _ _) (le_max_right _ _) o X hX S
          (Finset.mem_filter.mp hS).2
    _ ≤ (1 + Fintype.card m : ℝ) ^ Fintype.card ι * (A * R) ^ Fintype.card ι := by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) ?_
        have : 0 ≤ A := le_max_of_le_right (by linarith)
        positivity
    _ = _ := by rw [mul_pow, mul_pow]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position
end
