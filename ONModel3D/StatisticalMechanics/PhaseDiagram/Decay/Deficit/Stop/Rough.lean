module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Past
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Factor

/-! One matrix above the row squares of a family of rectangles, slow/far.md, the section on the
rough bound of all the frozen rows, positive/controller.md (7). The bounds add up, and products
with a prefix of the times have a bound by the factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {S : ℕ} {M M' : ℕ → Matrix m n ℝ} {a b : ℝ}

/-- One matrix lies above the row squares up to the time `S`. -/
def Rough (S : ℕ) (M : ℕ → Matrix m n ℝ) (a : ℝ) : Prop := ∃ E : Matrix m m ℝ, E.PosSemidef ∧
  norm 2 E ≤ a^2 ∧ ∀ s ≤ S, Below (M s * (M s)ᵀ) E

omit [DecidableEq m] [DecidableEq n] in
theorem dot_mul_transpose (A : Matrix m n ℝ) (x : m → ℝ) :
    x ⬝ᵥ (A * Aᵀ) *ᵥ x = (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by
  have h := dot_transpose_mul Aᵀ x
  rwa [transpose_transpose] at h

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem posSemidef_mul_transpose (A : Matrix m n ℝ) : (A * Aᵀ).PosSemidef := by
  have h := posSemidef_transpose_mul Aᵀ
  rwa [transpose_transpose] at h

omit [DecidableEq m] [DecidableEq n] in
theorem below_mul_transpose {A : Matrix m n ℝ} {E : Matrix m m ℝ} (hE : E.PosSemidef) :
    Below (A * Aᵀ) E ↔ ∀ x : m → ℝ, (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) ≤ x ⬝ᵥ E *ᵥ x := by
  rw [below_iff (posSemidef_mul_transpose A).isHermitian hE.isHermitian]
  simp only [dot_mul_transpose]

omit [DecidableEq n] in
theorem Rough.mono (h : Rough S M a) (ha : 0 ≤ a) (hab : a ≤ b) : Rough S M b := by
  obtain ⟨E,hE,h₁,h₂⟩ := h
  exact ⟨E,hE,h₁.trans (pow_le_pow_left₀ ha hab 2),h₂⟩

omit [DecidableEq n] in
theorem Rough.zero_eq (h : Rough S M 0) {s : ℕ} (hs : s ≤ S) : M s = 0 := by
  obtain ⟨E,hE,h₁,h₂⟩ := h
  have h₃ : E = 0 := eq_zero_of_norm (p := 2) (by norm_num)
    (le_antisymm (by simpa using h₁) (norm_nonneg _ _))
  have h₄ := h₂ s hs
  rw [h₃,below_mul_transpose PosSemidef.zero] at h₄
  have h₅ (x : m → ℝ) : (M s)ᵀ *ᵥ x = 0 := by
    have h₆ := h₄ x
    rw [zero_mulVec,dotProduct_zero] at h₆
    exact dotProduct_self_eq_zero.mp (le_antisymm h₆ (sum_nonneg fun _ _ => mul_self_nonneg _))
  have h₆ : (M s)ᵀ = 0 := by
    ext i j
    have h₇ := congrFun (h₅ (Pi.single j 1)) i
    simpa using h₇
  rw [← transpose_transpose (M s),h₆,transpose_zero]

omit [DecidableEq n] in
theorem Rough.congr (h : Rough S M a) (hM : ∀ s ≤ S, M s = M' s) : Rough S M' a := by
  obtain ⟨E,hE,h₁,h₂⟩ := h
  exact ⟨E,hE,h₁,fun s hs => by rw [← hM s hs]; exact h₂ s hs⟩

omit [DecidableEq n] in
theorem Rough.add (h : Rough S M a) (h' : Rough S M' b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Rough S (fun s => M s + M' s) (a+b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add]
    exact h'.congr fun s hs => by rw [h.zero_eq hs,zero_add]
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero]
    exact h.congr fun s hs => by rw [h'.zero_eq hs,add_zero]
  obtain ⟨E,hE,h₁,h₂⟩ := h
  obtain ⟨E',hE',h₁',h₂'⟩ := h'
  have hp : 0 ≤ (a+b)/a := by positivity
  have hq : 0 ≤ (a+b)/b := by positivity
  have hF : (((a+b)/a) • E + ((a+b)/b) • E').PosSemidef := (hE.smul hp).add (hE'.smul hq)
  refine ⟨_,hF,?_,fun s hs => (below_mul_transpose hF).mpr fun x => ?_⟩
  · refine (norm_add_le (by norm_num) _ _).trans ?_
    rw [norm_smul (by norm_num),norm_smul (by norm_num),abs_of_nonneg hp,abs_of_nonneg hq]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hp) (mul_le_mul_of_nonneg_left h₁' hq)).trans_eq ?_
    field_simp
  · have h₃ := (below_mul_transpose hE).mp (h₂ s hs) x
    have h₄ := (below_mul_transpose hE').mp (h₂' s hs) x
    rw [transpose_add,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add x,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₃ hp) (mul_le_mul_of_nonneg_left h₄ hq))
    simp only [dotProduct,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply]
    generalize ((M s)ᵀ *ᵥ x) i = y
    generalize ((M' s)ᵀ *ᵥ x) i = z
    have h₅ : (a+b)/a * (y*y) + (a+b)/b * (z*z) - (y+z)*(y+z) = (b*y - a*z)^2 / (a*b) := by
      field_simp
      ring
    have h₆ : 0 ≤ (b*y - a*z)^2 / (a*b) := by positivity
    linarith

omit [DecidableEq n] in
theorem rough_zero : Rough S (fun _ => (0 : Matrix m n ℝ)) 0 :=
  ⟨0,PosSemidef.zero,by rw [norm_zero (by norm_num)]; norm_num,fun s _ => by
    rw [Matrix.zero_mul]
    exact Below.refl 0⟩

omit [DecidableEq n] in
theorem Rough.sum {ι : Type} (I : Finset ι) {M : ι → ℕ → Matrix m n ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ I, Rough S (M i) (a i)) (ha : ∀ i ∈ I, 0 ≤ a i) :
    Rough S (fun s => ∑ i ∈ I, M i s) (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using rough_zero
  | insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i I)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)) fun j hj => ha j (mem_insert_of_mem hj))
      (ha i (mem_insert_self i I)) (sum_nonneg fun j hj => ha j (mem_insert_of_mem hj))

omit [DecidableEq n] in
theorem Rough.neg (h : Rough S M a) : Rough S (fun s => -M s) a := by
  obtain ⟨E,hE,h₁,h₂⟩ := h
  exact ⟨E,hE,h₁,fun s hs => by
    rw [transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    exact h₂ s hs⟩

theorem rough_const (A : Matrix m n ℝ) : Rough S (fun _ => A) (norm 4 A) := by
  refine ⟨A * Aᵀ,posSemidef_mul_transpose A,le_of_eq ?_,fun _ _ => Below.refl _⟩
  have h := norm_transpose_mul_self (p := 2) (by norm_num) Aᵀ
  rw [transpose_transpose] at h
  rw [h,norm_transpose (by norm_num)]
  norm_num

/-- The products with a prefix of the times. -/
theorem rough_prefix : ∃ C > 0, ∀ {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (S : ℕ) (t : l → ℕ) (U : Matrix l m ℝ)
    (V : Matrix l n ℝ), Rough S (fun s => Uᵀ * past t s * V) (C * (norm 8 U * norm 8 V)) ∧
      Rough S (fun s => Uᵀ * past t s * V) (C * (top U * norm 4 V)) ∧
      Rough S (fun s => Uᵀ * past t s * V) (C * (norm 4 U * top V)) := by
  obtain ⟨A,hA,h₁⟩ := exists_past (q := 4) (by norm_num)
  obtain ⟨B,hB,h₂⟩ := exists_past (q := 2) (by norm_num)
  refine ⟨1 + A + B,by positivity,fun {l m n} _ _ _ _ _ _ S t U V => ?_⟩
  have hU := norm_nonneg 8 U
  have hV := norm_nonneg 8 V
  have hU' := norm_nonneg 4 U
  have hV' := norm_nonneg 4 V
  have hU'' := top_nonneg U
  have hV'' := top_nonneg V
  have hW := posSemidef_mul_transpose V
  have e (s : ℕ) : Uᵀ * past t s * V * (Uᵀ * past t s * V)ᵀ =
      Uᵀ * (past t s * (V * Vᵀ) * past t s) * U := by
    rw [transpose_mul,transpose_mul,transpose_transpose,past_transpose]
    simp only [Matrix.mul_assoc]
  have key (D : Matrix l l ℝ) (hD : D.PosSemidef) (h : ∀ s, Below (past t s * (V * Vᵀ) * past t s) D)
      (s : ℕ) : Below (Uᵀ * past t s * V * (Uᵀ * past t s * V)ᵀ) (Uᵀ * D * U) := by
    rw [e s,Below,← Matrix.sub_mul,← Matrix.mul_sub]
    exact (h s).conjTranspose_mul_mul_same U
  have pos (D : Matrix l l ℝ) (hD : D.PosSemidef) : (Uᵀ * D * U).PosSemidef :=
    hD.conjTranspose_mul_mul_same U
  have hn (p : ℝ) (hp : 1 ≤ p) : norm p (V * Vᵀ) = norm (2*p) V ^ 2 := by
    have h := norm_transpose_mul_self hp Vᵀ
    rwa [transpose_transpose,norm_transpose (by linarith)] at h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨D,hD,h₃,h₄⟩ := h₁ t hW
    refine ⟨_,pos D hD,?_,fun s _ => key D hD h₄ s⟩
    rw [hn 4 (by norm_num)] at h₃
    norm_num at h₃
    have h₅ := norm_mul_le (p := 8/3) (q := 8) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      (Uᵀ * D) U
    have h₆ := norm_mul_le (p := 8) (q := 4) (r := 8/3) (by norm_num) (by norm_num) (by norm_num)
      Uᵀ D
    rw [norm_transpose (by norm_num)] at h₆
    calc norm 2 (Uᵀ * D * U) ≤ norm 8 U * norm 4 D * norm 8 U :=
          h₅.trans (mul_le_mul_of_nonneg_right h₆ hU)
      _ ≤ norm 8 U * (A * norm 8 V ^ 2) * norm 8 U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hU) hU
      _ = A * (norm 8 U * norm 8 V) ^ 2 := by ring
      _ ≤ (1 + A + B) ^ 2 * (norm 8 U * norm 8 V) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  · obtain ⟨D,hD,h₃,h₄⟩ := h₂ t hW
    refine ⟨_,pos D hD,?_,fun s _ => key D hD h₄ s⟩
    rw [hn 2 (by norm_num)] at h₃
    norm_num at h₃
    have h₅ := norm_mul_top_le (p := 2) (by norm_num) (Uᵀ * D) U
    have h₆ := norm_mul_le_top (p := 2) (by norm_num) Uᵀ D
    rw [top_transpose] at h₆
    calc norm 2 (Uᵀ * D * U) ≤ top U * norm 2 D * top U :=
          h₅.trans (mul_le_mul_of_nonneg_right h₆ hU'')
      _ ≤ top U * (B * norm 4 V ^ 2) * top U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hU'') hU''
      _ = B * (top U * norm 4 V) ^ 2 := by ring
      _ ≤ (1 + A + B) ^ 2 * (top U * norm 4 V) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  · have hD : ((top V)^2 • (1 : Matrix l l ℝ)).PosSemidef := PosSemidef.one.smul (sq_nonneg _)
    refine ⟨_,pos _ hD,?_,fun s _ => key _ hD (fun s => ?_) s⟩
    · have h₃ : Uᵀ * ((top V)^2 • (1 : Matrix l l ℝ)) * U = (top V)^2 • (Uᵀ * U) := by
        rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
      rw [h₃,norm_smul (by norm_num),norm_transpose_mul_self (by norm_num),abs_of_nonneg (sq_nonneg _)]
      norm_num
      calc top V ^ 2 * norm 4 U ^ 2 = 1 * (norm 4 U * top V) ^ 2 := by ring
        _ ≤ (1 + A + B) ^ 2 * (norm 4 U * top V) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = _ := by ring
    · have h₃ : past t s * (V * Vᵀ) * past t s = past t s * V * (past t s * V)ᵀ := by
        rw [transpose_mul,past_transpose]
        simp only [Matrix.mul_assoc]
      rw [h₃,below_mul_transpose hD]
      intro x
      rw [transpose_mul,past_transpose,← mulVec_mulVec,smul_mulVec,one_mulVec,dotProduct_smul,
        smul_eq_mul]
      have h₄ := mulVec_dot_le Vᵀ (past t s *ᵥ x)
      rw [top_transpose] at h₄
      refine h₄.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      refine sum_le_sum fun i _ => ?_
      rw [past,mulVec_diagonal]
      split_ifs
      · rw [one_mul]
      · rw [zero_mul,zero_mul]
        exact mul_self_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
