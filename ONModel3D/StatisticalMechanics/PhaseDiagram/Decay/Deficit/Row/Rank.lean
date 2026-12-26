module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.System
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The probability that one dyadic rank carries large eigenvalues, slow/far.md (6),
with constants independent of the dimension and of the rank. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset


/-- The logarithmic quantities are below any power. -/
theorem exists_width {δ : ℝ} (hδ : 0 < δ) : ∃ Cw : ℝ, 1 ≤ Cw ∧ ∀ m : ℝ, 1 ≤ m → ∃ (D L : ℕ) (W : ℝ),
    m^(10:ℝ) ≤ 2^D ∧ (2:ℝ)^D ≤ 2 * m^(10:ℝ) ∧ 16 * m^(12:ℝ) ≤ 2^L ∧ (D:ℝ) + 2 ≤ W ∧
      (L:ℝ) + 1 ≤ W ∧ 1 ≤ W ∧ W^10 ≤ Cw * m^δ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := 6 + 12 * (1/(δ/10) / Real.log 2)
  have hc : 1 ≤ c := by
    have : 0 ≤ 12 * (1/(δ/10) / Real.log 2) := by positivity
    simp only [c]; linarith
  refine ⟨c^10, one_le_pow₀ hc, fun m hm => ?_⟩
  have h0 : 0 < m := by linarith
  have hx (x : ℝ) (hx : 1 ≤ x) : x ≤ 2^⌈Real.logb 2 x⌉₊ ∧ (2:ℝ)^⌈Real.logb 2 x⌉₊ ≤ 2 * x ∧
      (⌈Real.logb 2 x⌉₊ : ℝ) ≤ Real.logb 2 x + 1 := by
    have h1 : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two hx
    have h2 := Nat.le_ceil (Real.logb 2 x)
    have h3 := (Nat.ceil_lt_add_one h1).le
    have h4 : (2:ℝ)^(Real.logb 2 x) = x :=
      Real.rpow_logb two_pos (by norm_num) (by linarith)
    refine ⟨?_, ?_, h3⟩
    · rw [← Real.rpow_natCast]
      conv_lhs => rw [← h4]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two h2
    · rw [← Real.rpow_natCast]
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two h3).trans (le_of_eq ?_)
      rw [Real.rpow_add two_pos, h4, Real.rpow_one, mul_comm]
  have hp (a : ℝ) (ha : 0 ≤ a) : 1 ≤ m^a := Real.one_le_rpow hm ha
  obtain ⟨a1,a2,a3⟩ := hx (m^(10:ℝ)) (hp _ (by norm_num))
  obtain ⟨b1,-,b3⟩ := hx (16 * m^(12:ℝ)) (by linarith [hp 12 (by norm_num)])
  have l0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg one_lt_two hm
  have l1 : Real.logb 2 (m^(10:ℝ)) = 10 * Real.logb 2 m := Real.logb_rpow_eq_mul_logb_of_pos h0
  have l2 : Real.logb 2 (16 * m^(12:ℝ)) = 4 + 12 * Real.logb 2 m := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos h0]
    congr 1
    rw [show (16:ℝ) = 2^(4:ℝ) by norm_num]
    exact Real.logb_rpow two_pos (by norm_num)
  have l3 : Real.logb 2 m ≤ m^(δ/10) * (1/(δ/10) / Real.log 2) := by
    have := Real.log_le_rpow_div h0.le (show 0 < δ/10 by positivity)
    rw [Real.logb, div_le_iff₀ hl]
    refine this.trans (le_of_eq ?_)
    field_simp
  refine ⟨_, _, 6 + 12 * Real.logb 2 m, a1, a2, b1, by linarith, by linarith, by linarith, ?_⟩
  have h1 : 6 + 12 * Real.logb 2 m ≤ c * m^(δ/10) := by
    have := hp (δ/10) (by positivity)
    simp only [c]; nlinarith
  refine (pow_le_pow_left₀ (by linarith) h1 10).trans (le_of_eq ?_)
  rw [mul_pow, rpow_nat h0]; congr 2; push_cast; ring

/-- The rank and the base as powers of the larger one. -/
theorem exists_exponent (a i₀ : ℕ) : ∃ κ μ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ 0 ≤ μ ∧ (κ = 1 ∨ μ = 1) ∧
    ((2:ℝ)^(max a i₀))^κ = 2^a ∧ ((2:ℝ)^(max a i₀))^μ = 2^i₀ := by
  have key (i j : ℕ) (hij : i ≤ j) : ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ ((2:ℝ)^j)^κ = 2^i := by
    obtain rfl | hj := Nat.eq_zero_or_pos j
    · exact ⟨0, le_rfl, zero_le_one, by simp [Nat.le_zero.mp hij]⟩
    · have hj' : (0:ℝ) < j := by exact_mod_cast hj
      refine ⟨i/j, by positivity, (div_le_one hj').mpr (by exact_mod_cast hij), ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_div_cancel₀ _ hj'.ne',
        Real.rpow_natCast]
  obtain h | h := le_total a i₀
  · obtain ⟨κ,h1,h2,h3⟩ := key a i₀ h
    rw [max_eq_right h]
    exact ⟨κ,1,h1,h2,zero_le_one,.inr rfl,h3,Real.rpow_one _⟩
  · obtain ⟨κ,h1,h2,h3⟩ := key i₀ a h
    rw [max_eq_left h]
    exact ⟨1,κ,zero_le_one,le_rfl,h1,.inl rfl,Real.rpow_one _,h3⟩

/-- The exponential is below any power. -/
theorem exists_exp_le {δ : ℝ} (hδ : 0 < δ) : ∃ Ce : ℝ, 0 < Ce ∧ ∀ m : ℝ, 1 ≤ m →
    Real.exp (-(m^δ/400)) ≤ Ce * m^(-2:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2/δ)
  refine ⟨n.factorial * 400^n, by positivity, fun m hm => ?_⟩
  have h0 : 0 < m := by linarith
  have hy : 0 < m^δ := Real.rpow_pos_of_pos h0 _
  have h1 := Real.pow_div_factorial_le_exp (m^δ/400) (by positivity) n
  have h2 : m^(2:ℝ) ≤ (m^δ)^n := by
    rw [rpow_nat h0]
    refine rpow_exp_le hm ?_
    rwa [div_le_iff₀ hδ, mul_comm] at hn
  rw [Real.exp_neg, Real.rpow_neg h0.le]
  have h3 : m^(2:ℝ) / (n.factorial * 400^n) ≤ Real.exp (m^δ/400) := by
    refine le_trans ?_ h1
    rw [div_pow, div_div, mul_comm (400^n : ℝ)]
    gcongr
  refine (inv_anti₀ (by have := Real.rpow_pos_of_pos h0 2; positivity) h3).trans (le_of_eq ?_)
  rw [inv_div, div_eq_mul_inv]

theorem gram_hermitian {R C : Type} [Fintype R] (N : ℕ → Matrix R C ℝ) (k : ℕ) :
    (gram N k).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, gram_transpose]

theorem prob_exists_le {Ω ι : Type} [Fintype Ω] (T : Schatten.Tree Ω) (s : Finset ι)
    (P : ι → Ω → Prop) : prob T (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, prob T (P i) := by
  classical
  simp only [prob_eq, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have h0 (i : ι) : 0 ≤ if P i ω then T.weight ω else 0 := by
    split_ifs; exacts [(T.pos ω).le, le_rfl]
  split_ifs with h
  · obtain ⟨i,hi,h⟩ := h
    refine le_trans ?_ (single_le_sum (fun i _ => h0 i) hi)
    rw [ite_eq_left h]
  · exact sum_nonneg fun i _ => h0 i

/-- The threshold of the eigenvalues at the rank `2 ^ a`. -/
def height (C₁ ζ d : ℝ) (i₀ a : ℕ) : ℝ :=
  C₁ * d * (((2:ℝ)^a)^(-(1/2):ℝ) * ((2:ℝ)^(max a i₀))^(-(ζ/2000)))

/-- The dyadic rank estimate with the cost of the tested increments. -/
theorem rank_tail_of_charge {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
      [DecidableEq R] [DecidableEq C] {c₀ d : ℝ} {i₀ : ℕ} (S : System T K R C ζ C₀ c₀ i₀) {x : Ω → ℝ},
      S.Charge x → 0 < c₀ → 0 < d → ∀ σ : Ω → ℕ, (∀ j < K, T.Known j (fun ω => σ ω ≤ j)) → ∀ a : ℕ,
        prob T (fun ω => σ ω < K ∧ S.costWith x ω ≤ d ∧ 2^a ≤ #{c | height C₁ ζ d i₀ a <
          (gram_hermitian (fun j => S.later σ j ω) K).eigenvalues c}) ≤
            C₁ * ((2:ℝ)^(max a i₀))^(-1:ℝ) * prob T (fun ω => σ ω < K) := by
  classical
  obtain ⟨Cw,hCw,hw⟩ := exists_width (show 0 < ζ/2000 by positivity)
  obtain ⟨Ce,hCe,he⟩ := exists_exp_le (show 0 < ζ/20 by positivity)
  let C₁ := max (100000 * C₀ * Cw) (2 * Cw * Ce)
  have hC₁ : 100000 * C₀ * Cw ≤ C₁ := le_max_left _ _
  have hC₁' : 2 * Cw * Ce ≤ C₁ := le_max_right _ _
  refine ⟨C₁, by nlinarith, fun {Ω} _ {T K R C} _ _ _ _ {c₀ d i₀} S {x} hx hc hd σ hσ a => ?_⟩
  obtain ⟨κ,μ,k1,k2,k3,k4,k5,k6⟩ := exists_exponent a i₀
  set m : ℝ := 2^(max a i₀)
  have hm : 1 ≤ m := one_le_pow₀ one_le_two
  have h0 : 0 < m := by linarith
  obtain ⟨Dp,L,W,w1,w2,w3,w4,w5,w6,w7⟩ := hw m hm
  have hS : Scale ζ C₀ m κ μ Dp L W := ⟨hζ,hζ',hC,hm,k1,k2,k3,k4,w1,w2,w3,w4,w5⟩
  obtain ⟨q,f,hq,hf,hf',hF⟩ := S.segments d hd (max a i₀) (le_max_right _ _)
  have hm2 : m^(-2*μ) = ((2^i₀)^2)⁻¹ := by
    rw [show -2*μ = μ*2*(-1) by ring, Real.rpow_mul h0.le, Real.rpow_mul h0.le, k6,
      Real.rpow_neg_one]
    norm_num
  let n : ℕ → ℕ → Ω → ((Fin (K+1) × C) × Fin (2^(Dp+1))) × (Fin q × Fin (K+1)) × R → ℝ :=
    fun s j ω => coef (fun j => S.later σ j ω) (fun j => S.A j ω) S.finish
      (mark (fun j => f j ω) K (fun j => S.D j ω) d m κ) (columnLevel ζ d m κ) (rowLevel c₀ m κ)
        K Dp (2^(Dp+1)) s j
  have hpath (ω : Ω) (h : S.costWith x ω ≤ d) := S.path_of_charge (κ := κ) hx hc hd hm2 σ h hq (hf' ω) (hF ω)
  have hlev : 0 < 32000 * level ζ C₀ m κ W d := by
    have := Real.rpow_pos_of_pos h0 (κ/2 - ζ/10)
    rw [level]; positivity
  -- one layer
  have h1 (s : ℕ) : prob T (fun ω => σ ω < K ∧ S.costWith x ω ≤ d ∧
      m^(ζ/20) * (32000 * level ζ C₀ m κ W d) < energy (n s) K ω) ≤
      2 * Real.exp (-(m^(ζ/20)/400)) * prob T (fun ω => σ ω < K) := by
    refine tail S.is_noise (n := n s) (fun j hj ω ω' h => ?_) hlev (fun ω h j hj => ?_)
      (fun ω h u hu => ?_) _
    · refine coef_congr (fun i hi => S.later_known hσ (by omega) ω ω' (T.anti hi h))
        (fun i hi => S.A_known i (by omega) ω ω' (T.anti hi h)) ?_
      have h2 : f j ω = f j ω' := hf j hj ω ω' h
      have h3 : segment K (fun j => S.D j ω) (segmentCost d m) j =
          segment K (fun j => S.D j ω') (segmentCost d m) j := by
        refine Fin.ext ?_
        rw [segment_eq hj.le, segment_eq hj.le]
        exact origin_congr fun i hi => S.D_known i (by omega) ω ω' (T.anti hi h)
      rw [mark, mark, h2, h3]
    · ext p
      have h2 : S.later σ j ω = 0 := S.later_zero (.inl (by omega))
      simp only [n, coef, h2, zero_mulVec, mulVec_zero, Pi.zero_apply, ite_self]
    · exact layer_bound_of_jump hS hd hc (hpath ω h) s hu
  -- all layers
  have h2 : prob T (fun ω => σ ω < K ∧ S.costWith x ω ≤ d ∧ 2^a ≤ #{c | height C₁ ζ d i₀ a <
      (gram_hermitian (fun j => S.later σ j ω) K).eigenvalues c}) ≤
      prob T (fun ω => ∃ s ∈ range (Dp+1), σ ω < K ∧ S.costWith x ω ≤ d ∧
        m^(ζ/20) * (32000 * level ζ C₀ m κ W d) < energy (n s) K ω) := by
    refine prob_mono T fun ω h => ?_
    by_contra! h3
    have h4 := eigen_count_of_jump hS hd hc (hpath ω h.2.1) (k := 2^a) (by push_cast; exact k5.symm)
      (fun s hs => h3 s (mem_range.mpr (Nat.lt_succ_of_le hs)) h.1 h.2.1)
      (gram_hermitian (fun j => S.later σ j ω) K)
    refine absurd (h.2.2.trans (card_le_card fun c hc' => ?_)) (not_le.mpr h4)
    rw [mem_filter] at hc' ⊢
    refine ⟨hc'.1, lt_of_le_of_lt ?_ hc'.2⟩
    rw [height]
    have e1 : ((2:ℝ)^a)^(-(1/2):ℝ) = m^(-κ/2) := by
      rw [← k5, ← Real.rpow_mul h0.le]; congr 1; ring
    have e2 : m^(-κ/2) * m^(-(ζ/2000)) * m^(ζ/2000) = m^(-κ/2) := by
      rw [mul_assoc, ← Real.rpow_add h0]; simp
    have e3 : m^(-κ/2 - ζ/1000) * m^(ζ/2000) = m^(-κ/2) * m^(-(ζ/2000)) := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring
    rw [e1]
    calc _ ≤ 100000 * C₀ * (Cw * m^(ζ/2000)) * d * m^(-κ/2 - ζ/1000) := by gcongr
      _ = 100000 * C₀ * Cw * d * (m^(-κ/2 - ζ/1000) * m^(ζ/2000)) := by ring
      _ ≤ _ := by rw [e3]; gcongr
  refine h2.trans ((prob_exists_le T _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun s _ => h1 s).trans ?_
  rw [card_range, nsmul_eq_mul]
  have h3 := prob_nonneg T fun ω => σ ω < K
  have h4 : ((Dp+1 : ℕ):ℝ) ≤ Cw * m := by
    have e1 : W ≤ W^10 := le_self_pow₀ w6 (by norm_num)
    have e2 : m^(ζ/2000) ≤ m := by
      conv_rhs => rw [← Real.rpow_one m]
      exact rpow_exp_le hm (by linarith)
    push_cast
    calc (Dp:ℝ) + 1 ≤ W^10 := by linarith
      _ ≤ _ := w7.trans (by gcongr)
  have h5 := he m hm
  have h6 : m * m^(-2:ℝ) = m^(-1:ℝ) := by
    nth_rw 1 [← Real.rpow_one m]
    rw [← Real.rpow_add h0]; norm_num
  calc _ ≤ (Cw * m) * (2 * (Ce * m^(-2:ℝ)) * prob T (fun ω => σ ω < K)) := by gcongr
    _ = (2 * Cw * Ce) * (m * m^(-2:ℝ)) * prob T (fun ω => σ ω < K) := by ring
    _ ≤ _ := by rw [h6]; gcongr

theorem rank_tail {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
      [DecidableEq R] [DecidableEq C] {c₀ d : ℝ} {i₀ : ℕ} (S : System T K R C ζ C₀ c₀ i₀),
      0 < c₀ → 0 < d → ∀ σ : Ω → ℕ, (∀ j < K, T.Known j (fun ω => σ ω ≤ j)) → ∀ a : ℕ,
        prob T (fun ω => σ ω < K ∧ S.cost ω ≤ d ∧ 2^a ≤ #{c | height C₁ ζ d i₀ a <
          (gram_hermitian (fun j => S.later σ j ω) K).eigenvalues c}) ≤
            C₁ * ((2:ℝ)^(max a i₀))^(-1:ℝ) * prob T (fun ω => σ ω < K) := by
  obtain ⟨C₁,hC₁,h⟩ := rank_tail_of_charge hζ hζ' hC
  exact ⟨C₁,hC₁,fun {Ω} _ {T K R C} _ _ _ _ {c₀ d i₀} S => h S S.charge⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
