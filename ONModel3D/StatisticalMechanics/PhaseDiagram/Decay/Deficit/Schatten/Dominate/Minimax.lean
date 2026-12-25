module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Attain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.Separation

/-! The smallest mixed norm of a common upper bound of a finite family of symmetric
matrices is given by duality, positive/dominance.md, the section on the dominating matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {ι Ω n : Type} [Fintype ι] [Fintype Ω] [Fintype n] [DecidableEq n] {p p' q q' K L : ℝ}

/-- The families with a common upper bound of small norm. -/
def dominated (ι : Type) (T : Tree Ω) (p q L : ℝ) : Set (ι × Ω × n × n → ℝ) :=
  {g | ∃ C : Ω → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) ∧ T.mixed p q C < L ∧
    ∀ i ω (x : n → ℝ), ∑ a, ∑ b, x a * g (i,ω,a,b) * x b ≤ x ⬝ᵥ C ω *ᵥ x}

omit [DecidableEq n] in
theorem dot_mulVec_eq (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ a, ∑ b, x a * A a b * x b := by
  simp only [dotProduct, mulVec, mul_sum, mul_assoc]

omit [Fintype ι] in
theorem convex_dominated (T : Tree Ω) (hp : 1 ≤ p) (hq : 1 < q) :
    Convex ℝ (dominated (n := n) ι T p q L) := by
  rintro g ⟨C,hC,h1,h2⟩ g' ⟨C',hC',h1',h2'⟩ a b ha hb hab
  refine ⟨fun ω => a • C ω + b • C' ω, fun ω => (smul_posSemidef (hC ω) ha).add
    (smul_posSemidef (hC' ω) hb), ?_, fun i ω x => ?_⟩
  · refine (T.mixed_add_le hp hq _ _).trans_lt ?_
    rw [T.mixed_smul (by linarith) hq, T.mixed_smul (by linarith) hq, abs_of_nonneg ha,
      abs_of_nonneg hb]
    have h3 : L = a * L + b * L := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with h0 | h0
    · have hb1 : b = 1 := by linarith
      rw [← h0, hb1]; linarith
    · have h4 := mul_lt_mul_of_pos_left h1 h0
      have h5 := mul_le_mul_of_nonneg_left h1'.le hb
      linarith
  · have h3 := mul_le_mul_of_nonneg_left (h2 i ω x) ha
    have h4 := mul_le_mul_of_nonneg_left (h2' i ω x) hb
    rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    refine le_trans (le_of_eq ?_) (add_le_add h3 h4)
    simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

theorem isOpen_dominated (T : Tree Ω) (hp : 1 ≤ p) (hq : 1 < q) :
    IsOpen (dominated (n := n) ι T p q L) := by
  rw [Metric.isOpen_iff]
  rintro g ⟨C,hC,h1,h2⟩
  have hp0 : 0 < p := by linarith
  set M := T.mixed p q fun _ => (1 : Matrix n n ℝ)
  have hM : 0 ≤ M := T.mixed_nonneg p q _
  let ε : ℝ := (L - T.mixed p q C) / (2 * (Fintype.card n * M + 1))
  have hd : 0 < L - T.mixed p q C := by linarith
  have hε : 0 < ε := by positivity
  have hε' : ε * Fintype.card n * M < L - T.mixed p q C := by
    have h3 : ε * (2 * (Fintype.card n * M + 1)) = L - T.mixed p q C :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n)) hM]
  refine ⟨ε, hε, fun g' hg => ⟨fun ω => C ω + (ε * Fintype.card n) • 1, fun ω =>
    (hC ω).add (smul_posSemidef PosSemidef.one (by positivity)), ?_, fun i ω x => ?_⟩⟩
  · refine (T.mixed_add_le hp hq _ _).trans_lt ?_
    rw [T.mixed_smul hp0 hq, abs_of_nonneg (by positivity)]
    linarith
  · rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have h3 (a b : n) : x a * g' (i,ω,a,b) * x b ≤
        x a * g (i,ω,a,b) * x b + ε * (|x a| * |x b|) := by
      have h4 : |g' (i,ω,a,b) - g (i,ω,a,b)| ≤ ε := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist g' g _).trans (Metric.mem_ball.mp hg).le
      have h5 := (le_abs_self _).trans_eq (abs_mul (x a * x b) (g' (i,ω,a,b) - g (i,ω,a,b)))
      rw [abs_mul] at h5
      have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (abs_nonneg (x a)) (abs_nonneg (x b)))
      linarith
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => h3 a b).trans ?_
    simp only [sum_add_distrib]
    refine add_le_add (h2 i ω x) ?_
    simp only [← mul_sum]
    rw [← sum_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have h4 := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) fun a => |x a|
    simp only [sq_abs, one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h4
    rw [← sq]
    refine h4.trans_eq ?_
    simp only [dotProduct, sq]

/-- A common upper bound exists as soon as the dual pairing is bounded. -/
theorem exists_dominating (T : Tree Ω) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hKL : K < L) (hL : 0 < L) {F : ι → Ω → Matrix n n ℝ} (hF : ∀ i ω, (F i ω).IsHermitian)
    (H : ∀ X : ι → Ω → Matrix n n ℝ, (∀ i ω, (X i ω).PosSemidef) →
      T.mean (fun ω => ∑ i, trace (F i ω * X i ω)) ≤ K * T.mixed p' q' fun ω => ∑ i, X i ω) :
    ∃ C : Ω → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) ∧ T.mixed p q C < L ∧
      ∀ i ω, Below (F i ω) (C ω) := by
  classical
  by_contra! hcon
  let g₀ : ι × Ω × n × n → ℝ := fun j => F j.1 j.2.1 j.2.2.1 j.2.2.2
  have h0 : g₀ ∉ dominated (n := n) ι T p q L := by
    rintro ⟨C,hC,h1,h2⟩
    obtain ⟨i,ω,h3⟩ := hcon C hC h1
    refine h3 ((below_iff (hF i ω) (hC ω).isHermitian).mpr fun x => ?_)
    rw [dot_mulVec_eq (F i ω)]
    exact h2 i ω x
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (convex_dominated T hp.lt.le hq.lt)
    (isOpen_dominated T hp.lt.le hq.lt) h0
  let c : ι × Ω × n × n → ℝ := fun j => f fun k => if j = k then 1 else 0
  have hfc (g : ι × Ω × n × n → ℝ) : f g = ∑ i, ∑ ω, ∑ a, ∑ b, g (i,ω,a,b) * c (i,ω,a,b) := by
    have h1 := LinearMap.pi_apply_eq_sum_univ (f : (ι × Ω × n × n → ℝ) →ₗ[ℝ] ℝ) g
    rw [Fintype.sum_prod_type] at h1
    simp only [Fintype.sum_prod_type, smul_eq_mul] at h1
    exact h1
  let X : ι → Ω → Matrix n n ℝ := fun i ω => Matrix.of fun a b =>
    (T.weight ω)⁻¹ * ((c (i,ω,a,b) + c (i,ω,b,a))/2)
  have hfX {G : ι → Ω → Matrix n n ℝ} (hG : ∀ i ω, (G i ω)ᵀ = G i ω) :
      f (fun j => G j.1 j.2.1 j.2.2.1 j.2.2.2) = T.mean fun ω => ∑ i, trace (G i ω * X i ω) := by
    rw [hfc, Tree.mean, sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 (a b : n) : G i ω a b = G i ω b a := congrFun (congrFun (hG i ω) b) a
    have h2 : ∑ a, ∑ b, G i ω a b * c (i,ω,b,a) = ∑ a, ∑ b, G i ω a b * c (i,ω,a,b) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h1]
    have h3 : trace (G i ω * X i ω) = (T.weight ω)⁻¹ * ∑ a, ∑ b, G i ω a b * c (i,ω,a,b) := by
      have h4 : trace (G i ω * X i ω) = (T.weight ω)⁻¹ * ((∑ a, ∑ b, G i ω a b * c (i,ω,b,a) +
          ∑ a, ∑ b, G i ω a b * c (i,ω,a,b))/2) := by
        simp only [trace, diag_apply, Matrix.mul_apply, X, Matrix.of_apply, ← sum_add_distrib,
          sum_div, mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      rw [h4, h2, add_self_div_two]
    rw [h3, mul_inv_cancel_left₀ (T.pos ω).ne']
  have hX (i : ι) (ω : Ω) : (X i ω).PosSemidef := by
    refine posSemidef_iff.mpr ⟨?_, fun x => ?_⟩
    · refine Matrix.ext fun a b => ?_
      simp only [conjTranspose_apply, star_trivial, X, Matrix.of_apply, add_comm]
    by_contra! hx
    let s : ℝ := -(T.weight ω * (x ⬝ᵥ X i ω *ᵥ x))
    have hs : 0 < s := neg_pos.mpr (mul_neg_of_pos_of_neg (T.pos ω) hx)
    let t : ℝ := |f g₀| / s
    have ht : 0 ≤ t := div_nonneg (abs_nonneg _) hs.le
    let G : ι → Ω → Matrix n n ℝ := fun i' ω' =>
      if i' = i ∧ ω' = ω then -t • vecMulVec x x else 0
    have hG (i' : ι) (ω' : Ω) : (G i' ω')ᵀ = G i' ω' := by
      simp only [G]
      split_ifs
      · rw [transpose_smul, transpose_vecMulVec]
      · rw [transpose_zero]
    have h1 : f (fun j => G j.1 j.2.1 j.2.2.1 j.2.2.2) = t * s := by
      rw [hfX hG, Tree.mean, sum_eq_single ω, sum_eq_single i]
      · simp only [G, and_self, ite_true, Matrix.smul_mul, trace_smul, vecMulVec_mul,
          trace_vecMulVec, smul_eq_mul]
        rw [dotProduct_comm x, ← dotProduct_mulVec]
        simp only [s]
        ring
      · intro i' _ hi
        simp only [G, hi, false_and, ite_false, Matrix.zero_mul, trace_zero]
      · simp
      · intro ω' _ hω
        simp only [G, hω, and_false, ite_false, Matrix.zero_mul, trace_zero, sum_const_zero,
          mul_zero]
      · simp
    have h2 := hf (fun j => G j.1 j.2.1 j.2.2.1 j.2.2.2) ⟨fun _ => 0, fun _ => PosSemidef.zero,
      by rwa [T.mixed_zero hp.pos hq.lt], fun i' ω' y => by
        rw [← dot_mulVec_eq (G i' ω') y, zero_mulVec, dotProduct_zero]
        simp only [G]
        split_ifs
        · have h3 : y ⬝ᵥ (-t • vecMulVec x x) *ᵥ y = -t * (x ⬝ᵥ y)^2 := by
            rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul,
              dotProduct_comm y]
            simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sq]
          rw [h3]
          nlinarith [mul_nonneg ht (sq_nonneg (x ⬝ᵥ y))]
        · rw [zero_mulVec, dotProduct_zero]⟩
    rw [h1, div_mul_cancel₀ _ hs.ne'] at h2
    exact absurd (le_abs_self (f g₀)) h2.not_ge
  obtain ⟨C,hC,h1,h2⟩ := T.exists_mixed_dual hp hq (X := fun ω => ∑ i, X i ω)
    fun ω => posSemidef_sum _ fun i _ => hX i ω
  set y := T.mixed p' q' fun ω => ∑ i, X i ω
  have hy : 0 ≤ y := T.mixed_nonneg p' q' _
  let d : ℝ := max K 0
  have hd : 0 ≤ d := le_max_right _ _
  have h3 := hf (fun j => (d • C j.2.1) j.2.2.1 j.2.2.2) ⟨fun ω => d • C ω,
    fun ω => smul_posSemidef (hC ω) hd, by
      rw [T.mixed_smul hp.pos hq.lt, abs_of_nonneg hd]
      exact (mul_le_of_le_one_right hd h1).trans_lt (max_lt hKL hL),
    fun i ω x => (dot_mulVec_eq (d • C ω) x).ge⟩
  have h4 : f (fun j => (d • C j.2.1) j.2.2.1 j.2.2.2) = d * y := by
    rw [hfX (G := fun _ ω => d • C ω) fun i ω => by
      rw [transpose_smul, posSemidef_transpose (hC ω)], ← h2, ← T.mean_mul]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_sum, ← trace_sum]
  have h5 : f g₀ ≤ K * y := by
    refine le_trans (le_of_eq ?_) (H X hX)
    exact hfX (G := F) fun i ω => by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hF i ω
  rw [h4] at h3
  have h6 := mul_le_mul_of_nonneg_right (le_max_left K 0) hy
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
