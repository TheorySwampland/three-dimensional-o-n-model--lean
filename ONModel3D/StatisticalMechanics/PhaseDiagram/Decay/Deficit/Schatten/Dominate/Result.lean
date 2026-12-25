module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Minimax
import Mathlib.Algebra.Order.Star.Real

/-! One matrix dominates all times of a matrix martingale, positive/dominance.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {n : Type} [Fintype n] [DecidableEq n] {p q : ℝ}

/-- The absolute value of a symmetric matrix. -/
theorem exists_abs (hq : 1 ≤ q) {H : Matrix n n ℝ} (hH : H.IsHermitian) : ∃ A : Matrix n n ℝ,
    A.PosSemidef ∧ norm q A = norm q H ∧ Below H A ∧ Below (-H) A := by
  let f : ℝ → ℝ := fun x => |x|
  have hf (i : n) : 0 ≤ f (hH.eigenvalues i) := abs_nonneg _
  have hd (x : n → ℝ) : x ⬝ᵥ H *ᵥ x = ∑ i, hH.eigenvalues i * (eigenvector hH i ⬝ᵥ x)^2 := by
    refine Eq.trans ?_ (dot_func hH (f := fun x => x) x)
    rw [func_id]
  refine ⟨func hH f, func_posSemidef hH hf, ?_, ?_, ?_⟩
  · have hq0 : 0 < q := by linarith
    refine (Real.rpow_left_inj (norm_nonneg q _) (norm_nonneg q _) hq0.ne').mp ?_
    rw [norm_func_rpow hH hq hf]
    let ε : n → ℝ := fun i => if 0 ≤ hH.eigenvalues i then 1 else -1
    have hε (i : n) : ε i * ε i = 1 := by simp only [ε]; split_ifs <;> norm_num
    have hεf (i : n) : f (hH.eigenvalues i) * ε i = hH.eigenvalues i := by
      simp only [ε, f]
      split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (not_le.mp h)]; ring
    refine (norm_rpow_eq hq (u := fun i => ε i • eigenvector hH i) (v := eigenvector hH)
      (c := fun i => f (hH.eigenvalues i)) (fun x => ?_) (bessel_eigenvector hH) hf ?_
      fun i => ?_).symm
    · simp only [smul_dotProduct, smul_eq_mul, mul_pow, sq (ε _), hε, one_mul]
      exact bessel_eigenvector hH x
    · conv_lhs => rw [spectral hH]
      exact sum_congr rfl fun i _ => by rw [smul_vecMulVec, smul_smul, hεf]
    · rw [mulVec_eigenvector, smul_dotProduct, dotProduct_smul, eigenvector_dot, ite_eq_left rfl,
        smul_eq_mul, smul_eq_mul, mul_one, ← hεf i, mul_left_comm, hε, mul_one, hεf]
  · refine (below_iff hH (func_isHermitian hH)).mpr fun x => ?_
    rw [dot_func, hd]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  · refine (below_iff hH.neg (func_isHermitian hH)).mpr fun x => ?_
    rw [dot_func, neg_mulVec, dotProduct_neg, hd, ← sum_neg_distrib]
    exact sum_le_sum fun i _ => by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)

/-- One matrix dominates all conditional means of a positive matrix. -/
theorem common_cond (hp : 1 < p) (hq : 2 ≤ q) : ∃ K, 0 ≤ K ∧ ∀ {Ω n : Type} [Fintype Ω]
    [Fintype n] [DecidableEq n] (T : Tree Ω) {G : Ω → Matrix n n ℝ}
    (_ : ∀ ω, (G ω).PosSemidef) (S : ℕ), ∃ C : Ω → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) ∧
      T.mixed p q C ≤ K * T.mixed p q G ∧ ∀ s < S, ∀ ω, Below (T.cond s G ω) (C ω) := by
  have hq1 : 1 < q := by linarith
  have hp' := Real.HolderConjugate.conjExponent hp
  have hq' := Real.HolderConjugate.conjExponent hq1
  set p' := p.conjExponent
  set q' := q.conjExponent
  have hq2 : q' ≤ 2 := by
    have h1 := hq'.sub_one_mul_conj
    nlinarith [hq'.symm.pos]
  let κ : ℝ := p' * growth p' q' + 1
  have hκ : 0 < κ := add_pos_of_nonneg_of_pos
    (mul_nonneg hp'.symm.nonneg (growth_nonneg hp'.symm.lt q')) one_pos
  refine ⟨2*κ, by linarith, fun {Ω n} _ _ _ T {G} hG S => ?_⟩
  have hm := T.mixed_nonneg p q G
  rcases hm.eq_or_lt with h0 | h0
  · refine ⟨fun _ => 0, fun _ => PosSemidef.zero, ?_, fun s _ ω => ?_⟩
    · rw [T.mixed_zero hp'.pos hq1]; positivity
    · have h1 := T.moment_rpow hp'.pos fun ω => norm q (G ω)
      rw [show T.moment p (fun ω => norm q (G ω)) = 0 from h0.symm,
        Real.zero_rpow hp'.ne_zero, Tree.mean] at h1
      have h2 := (sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (T.pos ω).le
        (Real.rpow_nonneg (abs_nonneg _) p)).mp h1.symm
      have h3 : G = fun _ => 0 := funext fun ω => by
        have h4 := (mul_eq_zero.mp (h2 ω (mem_univ ω))).resolve_left (T.pos ω).ne'
        rw [abs_of_nonneg (norm_nonneg q _),
          Real.rpow_eq_zero (norm_nonneg q _) hp'.ne_zero] at h4
        exact eq_zero_of_norm hq1.le h4
      rw [h3, Tree.cond_const]
      exact Below.refl 0
  have key (X : Fin S → Ω → Matrix n n ℝ) (hX : ∀ s ω, (X s ω).PosSemidef) :
      T.mean (fun ω => ∑ s : Fin S, trace (T.cond (s:ℕ) G ω * X s ω)) ≤
        κ * T.mixed p q G * T.mixed p' q' fun ω => ∑ s, X s ω := by
    let X' : ℕ → Ω → Matrix n n ℝ := fun s => if hs : s < S then X ⟨s,hs⟩ else fun _ => 0
    have hX' (s : ℕ) (ω : Ω) : (X' s ω).PosSemidef := by
      simp only [X']
      split_ifs with hs
      · exact hX _ ω
      · exact PosSemidef.zero
    have hXX (s : Fin S) : X' s = X s := by simp only [X', s.isLt, dite_true]
    have h1 : T.mean (fun ω => ∑ s : Fin S, trace (T.cond (s:ℕ) G ω * X s ω)) =
        T.mean fun ω => trace (G ω * ∑ s ∈ range S, T.cond s (X' s) ω) := by
      simp only [Matrix.mul_sum, trace_sum, T.mean_sum, sum_range, hXX]
      exact sum_congr rfl fun s _ => T.mean_pairing
        ((LinearMap.mul ℝ (Matrix n n ℝ)).compr₂ (traceLinearMap n ℝ ℝ)) s G (X s)
    have h2 := moment_cond_sum_le hp'.symm.lt hq'.symm hq2 T hX' S
    rw [h1]
    refine (T.mean_trace_le hp' hq' hG _).trans ?_
    rw [mul_comm κ, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hm
    simp only [sum_range, hXX]
    exact mul_le_mul_of_nonneg_right (by simp only [κ]; linarith) (T.mixed_nonneg p' q' _)
  obtain ⟨C,hC,h1,h2⟩ := exists_dominating (ι := Fin S) T hp' hq' (K := κ * T.mixed p q G)
    (L := 2*κ*T.mixed p q G) (by nlinarith [mul_pos hκ h0]) (by positivity)
    (F := fun s ω => T.cond s G ω)
    (fun s ω => (Tree.cond_posSemidef hG ω).isHermitian) key
  exact ⟨C,hC,h1.le,fun s hs ω => h2 ⟨s,hs⟩ ω⟩

/-- One matrix dominates a matrix martingale and its negative. -/
theorem common_bound (hp : 1 < p) (hq : 2 ≤ q) : ∃ K, 0 ≤ K ∧ ∀ {Ω n : Type} [Fintype Ω]
    [Fintype n] [DecidableEq n] (T : Tree Ω) {H : Ω → Matrix n n ℝ}
    (_ : ∀ ω, (H ω).IsHermitian) (S : ℕ), ∃ C : Ω → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) ∧
      T.mixed p q C ≤ K * T.mixed p q H ∧
      ∀ s < S, ∀ ω, Below (T.cond s H ω) (C ω) ∧ Below (-T.cond s H ω) (C ω) := by
  obtain ⟨K,hK,h⟩ := common_cond hp hq
  refine ⟨K,hK,fun {Ω n} _ _ _ T {H} hH S => ?_⟩
  choose A hA hA' h1 h2 using fun ω => exists_abs (q := q) (by linarith) (hH ω)
  obtain ⟨C,hC,h3,h4⟩ := h T hA S
  refine ⟨C,hC,?_,fun s hs ω => ⟨Below.trans ?_ (h4 s hs ω), Below.trans ?_ (h4 s hs ω)⟩⟩
  · simpa only [Tree.mixed, hA'] using h3
  · have h5 := Tree.cond_posSemidef (T := T) (s := s) h1 ω
    rwa [T.cond_sub] at h5
  · have h5 := Tree.cond_posSemidef (T := T) (s := s) h2 ω
    simp only [sub_neg_eq_add, T.cond_add] at h5
    rwa [Below, sub_neg_eq_add]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
