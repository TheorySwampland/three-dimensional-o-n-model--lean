module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle

/-! The four-label comparison, large-charge/labelexchange.md, (1), for every
choice of the four signs: two of each sign, three of one sign, and four equal
signs. The remaining sign patterns follow from the conjugation symmetry of
tables. Finite ferromagnetic graphs, arbitrary nonnegative windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

variable {I E : Type*} [Fintype I] [Fintype E] [Nonempty I] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {P M : Multiset (I → ℝ)} {a b c d : I → ℝ}

theorem square_sign (n : ℕ) (x y : ℝ) : (-1) ^ n * x * ((-1) ^ n * y) = x * y := by
  rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

section
variable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
  (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f)
include hij hJ ha hb hc hd hP hM

/-- Two positive and two negative labels. -/
theorem table_cross :
    √(table u v J i j (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * table u v J i j P M) ≤
        √(table u v J i j (a ::ₘ P) (c ::ₘ M) * table u v J i j (b ::ₘ P) (d ::ₘ M)) +
        √(table u v J i j (a ::ₘ P) (d ::ₘ M) * table u v J i j (b ::ₘ P) (c ::ₘ M)) ∧
      √(table u v J i j (a ::ₘ P) (c ::ₘ M) * table u v J i j (b ::ₘ P) (d ::ₘ M)) ≤
        √(table u v J i j (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * table u v J i j P M) +
        √(table u v J i j (a ::ₘ P) (d ::ₘ M) * table u v J i j (b ::ₘ P) (c ::ₘ M)) := by
  by_cases h : P.card = M.card
  swap
  · simp [table_zero hij h, table_zero (P := a ::ₘ P) (M := c ::ₘ M) hij (by simpa using h),
      table_zero (P := a ::ₘ P) (M := d ::ₘ M) hij (by simpa using h)]
  have hn {Q K : Multiset (I → ℝ)} (hQ : ∀ f ∈ Q, 0 ≤ f) (hK : ∀ f ∈ K, 0 ≤ f) :
      0 ≤ table u v J i j Q K := table_nonneg hij hJ hQ hK
  have haP := Multiset.forall_mem_cons.mpr ⟨ha, hP⟩
  have hbP := Multiset.forall_mem_cons.mpr ⟨hb, hP⟩
  have hcM := Multiset.forall_mem_cons.mpr ⟨hc, hM⟩
  have hdM := Multiset.forall_mem_cons.mpr ⟨hd, hM⟩
  have key := triangle_of_line
    (mul_nonneg (hn (Multiset.forall_mem_cons.mpr ⟨ha, hbP⟩)
      (Multiset.forall_mem_cons.mpr ⟨hc, hdM⟩)) (hn hP hM))
    (hn hbP hdM) (hn hbP hcM) (hn haP hdM) (hn haP hcM) fun x => by
    induction P using Quotient.inductionOn with | _ P
    induction M using Quotient.inductionOn with | _ M
    have h' : P.length = M.length := h
    have hx := products (u := u) (v := v) hij hJ x ha hb (ray_causal hij hc (s := -1) (by simp))
      (ray_causal hij hd (s := -1) (by simp)) hP hM
    have hz (Q K : List (I → ℝ)) (hh : Q.length ≠ K.length) : table u v J i j Q K = 0 :=
      table_zero hij hh
    rw [sheared_negative hij, sheared_negative hij, sheared_negative hij, sheared_negative hij,
      square_sign, square_sign, hz P (c :: M) (by simp; omega), hz P (d :: M) (by simp; omega),
      hz P (c :: d :: M) (by simp; omega), hz (a :: b :: P) M (by simp; omega),
      hz (a :: b :: P) (c :: M) (by simp; omega), hz (a :: b :: P) (d :: M) (by simp; omega),
      hz (a :: P) M (by simp; omega), hz (b :: P) M (by simp; omega),
      hz (a :: P) (c :: d :: M) (by simp; omega), hz (b :: P) (c :: d :: M) (by simp; omega)] at hx
    change x * (table u v J i j (a :: b :: P : List _) (c :: d :: M : List _) *
      table u v J i j P M) ≤ (table u v J i j (b :: P : List _) (d :: M : List _) +
        x * table u v J i j (b :: P : List _) (c :: M : List _)) *
      (table u v J i j (a :: P : List _) (d :: M : List _) +
        x * table u v J i j (a :: P : List _) (c :: M : List _))
    linarith only [hx]
  rw [mul_comm (table u v J i j (b ::ₘ P) (d ::ₘ M)), mul_comm (table u v J i j (b ::ₘ P) _)] at key
  exact key

/-- Three positive labels and a negative one. -/
theorem table_slide :
    √(table u v J i j (a ::ₘ b ::ₘ P) (c ::ₘ M) * table u v J i j (d ::ₘ P) M) ≤
      √(table u v J i j (a ::ₘ d ::ₘ P) (c ::ₘ M) * table u v J i j (b ::ₘ P) M) +
      √(table u v J i j (b ::ₘ d ::ₘ P) (c ::ₘ M) * table u v J i j (a ::ₘ P) M) := by
  by_cases h : M.card = P.card + 1
  swap
  · have h' : (d ::ₘ P).card ≠ M.card := by simpa [eq_comm] using h
    rw [table_zero hij h', mul_zero, Real.sqrt_zero]
    positivity
  have hn {Q K : Multiset (I → ℝ)} (hQ : ∀ f ∈ Q, 0 ≤ f) (hK : ∀ f ∈ K, 0 ≤ f) :
      0 ≤ table u v J i j Q K := table_nonneg hij hJ hQ hK
  have haP := Multiset.forall_mem_cons.mpr ⟨ha, hP⟩
  have hbP := Multiset.forall_mem_cons.mpr ⟨hb, hP⟩
  have hdP := Multiset.forall_mem_cons.mpr ⟨hd, hP⟩
  have hcM := Multiset.forall_mem_cons.mpr ⟨hc, hM⟩
  have key := triangle_of_line
    (mul_nonneg (hn (Multiset.forall_mem_cons.mpr ⟨ha, hbP⟩) hcM) (hn hdP hM))
    (hn hbP hM) (hn (Multiset.forall_mem_cons.mpr ⟨hb, hdP⟩) hcM) (hn haP hM)
    (hn (Multiset.forall_mem_cons.mpr ⟨ha, hdP⟩) hcM) fun x => by
    induction P using Quotient.inductionOn with | _ P
    induction M using Quotient.inductionOn with | _ M
    have h' : M.length = P.length + 1 := h
    have hx := products (u := u) (v := v) hij hJ (-x) ha hb (ray_causal hij hc (s := -1) (by simp))
      (ray_causal hij hd (s := 1) (by simp)) hP hM
    have hz (Q K : List (I → ℝ)) (hh : Q.length ≠ K.length) : table u v J i j Q K = 0 :=
      table_zero hij hh
    have hs (e : I → ℝ) : table u v J i j (d :: e :: P : List _) (c :: M : List _) =
        table u v J i j (e :: d :: P : List _) (c :: M : List _) := by
      rw [Multiset.coe_eq_coe.mpr (List.Perm.swap e d P)]
    rw [sheared_mixed hij, sheared_mixed hij, sheared_mixed hij, sheared_mixed hij,
      square_sign, square_sign, hz P M (by omega), hz P (c :: M) (by simp; omega),
      hz (d :: P) (c :: M) (by simp; omega), hz (a :: b :: P) M (by simp; omega),
      hz (d :: a :: b :: P) M (by simp; omega), hz (d :: a :: b :: P) (c :: M) (by simp; omega),
      hz (a :: P) (c :: M) (by simp; omega), hz (b :: P) (c :: M) (by simp; omega),
      hz (d :: a :: P) M (by simp; omega), hz (d :: b :: P) M (by simp; omega), hs, hs] at hx
    change x * (table u v J i j (a :: b :: P : List _) (c :: M : List _) *
      table u v J i j (d :: P : List _) M) ≤ (table u v J i j (b :: P : List _) M +
        x * table u v J i j (b :: d :: P : List _) (c :: M : List _)) *
      (table u v J i j (a :: P : List _) M +
        x * table u v J i j (a :: d :: P : List _) (c :: M : List _))
    linarith only [hx]
  rw [mul_comm (table u v J i j (b ::ₘ P) M)] at key
  exact key.1

omit hc in
/-- Four positive labels. -/
theorem table_quad (hc : 0 ≤ c) :
    √(table u v J i j (a ::ₘ b ::ₘ P) M * table u v J i j (c ::ₘ d ::ₘ P) M) ≤
      √(table u v J i j (a ::ₘ c ::ₘ P) M * table u v J i j (b ::ₘ d ::ₘ P) M) +
      √(table u v J i j (a ::ₘ d ::ₘ P) M * table u v J i j (b ::ₘ c ::ₘ P) M) := by
  by_cases h : M.card = P.card + 2
  swap
  · have h' : (c ::ₘ d ::ₘ P).card ≠ M.card := by simpa [eq_comm] using h
    rw [table_zero hij h', mul_zero, Real.sqrt_zero]
    positivity
  have hn {Q K : Multiset (I → ℝ)} (hQ : ∀ f ∈ Q, 0 ≤ f) (hK : ∀ f ∈ K, 0 ≤ f) :
      0 ≤ table u v J i j Q K := table_nonneg hij hJ hQ hK
  have two {e f : I → ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) : ∀ g ∈ e ::ₘ f ::ₘ P, 0 ≤ g :=
    Multiset.forall_mem_cons.mpr ⟨he, Multiset.forall_mem_cons.mpr ⟨hf, hP⟩⟩
  have key := triangle_of_line
    (mul_nonneg (hn (two ha hb) hM) (hn (two hc hd) hM))
    (hn (two hb hd) hM) (hn (two hb hc) hM) (hn (two ha hd) hM) (hn (two ha hc) hM) fun x => by
    induction P using Quotient.inductionOn with | _ P
    induction M using Quotient.inductionOn with | _ M
    have h' : M.length = P.length + 2 := h
    have hx := products (u := u) (v := v) hij hJ x ha hb (ray_causal hij hc (s := 1) (by simp))
      (ray_causal hij hd (s := 1) (by simp)) hP hM
    have hz (Q K : List (I → ℝ)) (hh : Q.length ≠ K.length) : table u v J i j Q K = 0 :=
      table_zero hij hh
    have hs (e f : I → ℝ) : table u v J i j (e :: f :: P : List _) M =
        table u v J i j (f :: e :: P : List _) M := by
      rw [Multiset.coe_eq_coe.mpr (List.Perm.swap f e P)]
    rw [sheared_positive hij, sheared_positive hij, sheared_positive hij, sheared_positive hij,
      square_sign, square_sign, hz P M (by omega), hz (c :: P) M (by simp; omega),
      hz (d :: P) M (by simp; omega), hz (c :: a :: b :: P) M (by simp; omega),
      hz (d :: a :: b :: P) M (by simp; omega), hz (c :: d :: a :: b :: P) M (by simp; omega),
      hz (a :: P) M (by simp; omega), hz (b :: P) M (by simp; omega),
      hz (c :: d :: a :: P) M (by simp; omega), hz (c :: d :: b :: P) M (by simp; omega),
      hs c a, hs c b, hs d a, hs d b] at hx
    change x * (table u v J i j (a :: b :: P : List _) M *
      table u v J i j (c :: d :: P : List _) M) ≤ (table u v J i j (b :: d :: P : List _) M +
        x * table u v J i j (b :: c :: P : List _) M) *
      (table u v J i j (a :: d :: P : List _) M + x * table u v J i j (a :: c :: P : List _) M)
    linarith only [hx]
  rw [mul_comm (table u v J i j (b ::ₘ d ::ₘ P) M),
    mul_comm (table u v J i j (b ::ₘ c ::ₘ P) M)] at key
  exact key.1

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
