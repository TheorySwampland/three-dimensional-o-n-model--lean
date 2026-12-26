module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Tensor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Sort

/-! A single positive matrix dominating the outer products of a family of tensors.
The bounds are recorded after taking the square root of the Schatten norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Matrix Schatten Table.Partition

open scoped Kronecker

variable {m n W W' ι : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {a b d : ℝ} {X Y : W → n → ℝ} {f : W → ℝ}

omit [DecidableEq n] in
theorem outer_dot (x y : n → ℝ) : y ⬝ᵥ vecMulVec x x *ᵥ y = (x ⬝ᵥ y)^2 := by
  rw [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm y x,sq]
  rfl

omit [DecidableEq n] in
theorem outer_sum (s : Finset ι) (v : ι → n → ℝ) :
    Below (vecMulVec (fun i => ∑ t ∈ s, v t i) (fun i => ∑ t ∈ s, v t i))
      ((#s:ℝ) • ∑ t ∈ s, vecMulVec (v t) (v t)) := by
  have h := (posSemidef_sum s fun i _ => outer_pos (v i)).smul (Nat.cast_nonneg (α := ℝ) #s)
  refine (below_iff (outer_pos _).isHermitian h.isHermitian).mpr fun x => ?_
  rw [outer_dot,smul_mulVec,dotProduct_smul,smul_eq_mul,sum_mulVec,dotProduct_sum]
  have he : (fun i => ∑ t ∈ s, v t i) = ∑ t ∈ s, v t := by ext; simp
  simp only [he,sum_dotProduct,outer_dot]
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) fun t => v t ⬝ᵥ x

omit [DecidableEq n] [Fintype n] in
theorem outer_mul (r : ℝ) (x : n → ℝ) :
    vecMulVec (fun i => r * x i) (fun i => r * x i) = (r^2) • vecMulVec x x := by
  ext
  simp only [vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq n] [Fintype n] in
theorem smul_below {A : Matrix n n ℝ} (h : A.PosSemidef) (le : a ≤ b) :
    Below (a • A) (b • A) := by
  rw [Below,← sub_smul]
  exact h.smul (sub_nonneg.mpr le)

/-- One matrix dominates all the indicated rank-one matrices. -/
def Major (X : W → n → ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ M : Matrix n n ℝ, M.PosSemidef ∧ Schatten.norm (7/2) M ≤ a^2 ∧
    ∀ t, Below (vecMulVec (X t) (X t)) M

theorem Major.mono (h : Major X a) (e : a ≤ b) : Major X b := by
  obtain ⟨ha,M,hM,hn,hb⟩ := h
  exact ⟨ha.trans e,M,hM,hn.trans (pow_le_pow_left₀ ha e 2),hb⟩

theorem Major.const (x : n → ℝ) : Major (fun _ : W => x) (size x) :=
  ⟨size_nonneg _,_,outer_pos x,(norm_outer (by norm_num) x).le,fun _ => Below.refl _⟩

theorem Major.zero (h : 0 ≤ a) : Major (fun _ : W => fun _ : n => (0:ℝ)) a :=
  (Major.const _).mono (by simpa [size] using h)

theorem Major.comp (h : Major X a) (g : W' → W) : Major (fun t => X (g t)) a := by
  obtain ⟨ha,M,hM,hn,hb⟩ := h
  exact ⟨ha,M,hM,hn,fun t => hb (g t)⟩

theorem Major.mul (h : Major X a) (hb : 0 ≤ b) (hf : ∀ t, |f t| ≤ b) :
    Major (fun t i => f t * X t i) (b*a) := by
  obtain ⟨ha,M,hM,hn,hm⟩ := h
  refine ⟨mul_nonneg hb ha,b^2 • M,hM.smul (sq_nonneg _),?_,fun t => ?_⟩
  · rw [Schatten.norm_smul (by norm_num),abs_of_nonneg (sq_nonneg _),mul_pow]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  rw [outer_mul]
  exact ((hm t).smul (sq_nonneg _)).trans (smul_below hM (by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf t) 2))

theorem Major.neg (h : Major X a) : Major (fun t i => -X t i) a := by
  simpa using h.mul (f := fun _ => -1) zero_le_one (by simp)

theorem Major.sum (s : Finset ι) (ha : 0 ≤ a) {V : ι → W → n → ℝ}
    (h : ∀ i ∈ s, Major (V i) a) :
    Major (fun t x => ∑ i ∈ s, V i t x) (#s * a) := by
  choose! M hM hn hb using fun i hi => (h i hi).2
  refine ⟨by positivity,(#s:ℝ) • ∑ i ∈ s, M i,
    (posSemidef_sum _ hM).smul (Nat.cast_nonneg _),?_,fun t => ?_⟩
  · rw [Schatten.norm_smul (by norm_num),abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left
      ((norm_sum_le (by norm_num) _ _).trans (sum_le_sum hn)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    ring
  exact (outer_sum s fun i => V i t).trans
    ((Below.sum (fun i hi => hb i hi t)).smul (Nat.cast_nonneg _))

theorem Major.add (hx : Major X a) (hy : Major Y a) : Major (fun t i => X t i + Y t i) (2*a) := by
  have h := Major.sum (univ : Finset Bool) hx.1 (V := fun b => if b then X else Y)
    (fun b _ => by cases b <;> assumption)
  simpa [Fintype.sum_bool] using h

theorem Major.reindex (h : Major X a) (e : m → n) (he : Function.Injective e) :
    Major (fun t i => X t (e i)) a := by
  obtain ⟨ha,M,hM,hn,hb⟩ := h
  exact ⟨ha,M.submatrix e e,hM.submatrix e,(norm_part_le (by norm_num) M he he).trans hn,
    fun t => sub_le (f := e) (hb t)⟩

theorem Major.prod {Y : W → m → ℝ} (hx : Major X a) (hy : Major Y b) :
    Major (fun t (i : n × m) => X t i.1 * Y t i.2) (a*b) := by
  obtain ⟨ha,M,hM,h₁,h₂⟩ := hx
  obtain ⟨hb,N,hN,h₃,h₄⟩ := hy
  refine ⟨mul_nonneg ha hb,M ⊗ₖ N,hM.kronecker hN,?_,fun t => ?_⟩
  · rw [mul_pow]
    exact (norm_tensor_le (by norm_num) hM hN).trans
      (mul_le_mul h₁ h₃ (norm_nonneg _ _) (sq_nonneg _))
  have he : vecMulVec (fun i : n × m => X t i.1 * Y t i.2) (fun i : n × m => X t i.1 * Y t i.2) =
      vecMulVec (X t) (X t) ⊗ₖ vecMulVec (Y t) (Y t) := by
    ext
    simp only [vecMulVec_apply,kroneckerMap_apply]
    ring
  rw [he]
  exact tensor_le (outer_pos _) hN (h₂ t) (h₄ t)

/-- Common domination also passes to products over a finite family of disjoint slots. -/
theorem Major.pi {A : Type} [Fintype A] [DecidableEq A] {α : A → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {U : ∀ i, W → α i → ℝ}
    {c : A → ℝ} (h : ∀ i, Major (U i) (c i)) :
    Major (fun t (x : ∀ i, α i) => ∏ i, U i t (x i)) (∏ i, c i) := by
  let P (A : Type) [Fintype A] : Prop := ∀ [DecidableEq A] (α : A → Type)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (U : ∀ i, W → α i → ℝ) (c : A → ℝ),
    (∀ i, Major (U i) (c i)) →
    Major (fun t (x : ∀ i, α i) => ∏ i, U i t (x i)) (∏ i, c i)
  suffices h₁ : P A from h₁ α U c h
  refine Fintype.induction_empty_option (P := P) ?_ ?_ ?_ A
  · intro A A' _ e hA _ α _ _ U c h
    classical
    let := Fintype.ofEquiv A' e.symm
    have k := hA (fun i => α (e i)) (fun i => U (e i)) (fun i => c (e i)) fun i => h (e i)
    have k := k.reindex _ (Equiv.piCongrLeft α e).symm.injective
    rw [Equiv.prod_comp e c] at k
    convert k using 3 with t x
    exact (Equiv.prod_comp e fun i => U i t (x i)).symm
  · intro _ α _ _ U c _
    simpa [size] using Major.const (W := W) (fun _ : (∀ i, α i) => (1:ℝ))
  · intro A _ hA _ α _ _ U c h
    classical
    have k := (h none).prod (hA (fun i => α (some i)) (fun i => U (some i))
      (fun i => c (some i)) fun i => h (some i))
    have k := k.reindex _ (Equiv.piOptionEquivProd (β := α)).injective
    rw [Fintype.prod_option]
    convert k using 3 with t x
    exact Fintype.prod_option _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
