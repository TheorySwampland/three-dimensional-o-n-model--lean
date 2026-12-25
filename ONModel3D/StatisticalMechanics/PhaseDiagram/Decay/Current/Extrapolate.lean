module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-! Extrapolation to the origin from squares, ward/peak.md (6)-(7).
The symmetric nodes of ward/flux/chart.md give weights at most two. A function
of several commuting shifts with small high differences is close to a polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open Polynomial fwdDiff Finset

/-- Approximation by a polynomial of bounded degree at the integers up to `X`. -/
def Near (X n : ℕ) (E : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ≤ X, |f x - p.eval (x:ℝ)| ≤ E

/-- The differences at the origin of order at least `r` decay factorially. -/
def Smooth (X r : ℕ) (K ε : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i ≤ X, r ≤ i → |Δ_[1]^[i] f 0| ≤ K * (ε * i)^i

theorem Near.mono {X n n' : ℕ} {E E' : ℝ} {f : ℕ → ℝ} (h : Near X n E f) (hn : n ≤ n')
    (hE : E ≤ E') : Near X n' E' f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.trans hn,fun x hx => (he x hx).trans hE⟩

theorem Near.extrapolate {m n : ℕ} {E B : ℝ} {f : ℕ → ℝ} (h : Near (m^2) n E f) (hn : n < m)
    (hb : ∀ j, 1 ≤ j → j ≤ m → |f (j^2)| ≤ B) : |f 0| ≤ 2*m*B + (2*m+1)*E := by
  obtain ⟨p,hp,he⟩ := h
  let P : ℝ[X] := p.comp ((X - C (m:ℝ))^2)
  have hP : P.natDegree < 2*m := by
    refine (natDegree_comp_le (p := p)).trans_lt ?_
    rw [natDegree_pow, natDegree_X_sub_C]
    omega
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  let c (k : ℕ) : ℝ := (-1)^(2*m-k) * (2*m).choose k
  let v (k : ℕ) : ℝ := p.eval (((k:ℝ)-m)^2)
  have h1 : ∑ k ∈ range (2*m+1), c k * v k = 0 := by
    rw [Pi.zero_apply] at h0
    rw [← h0]
    refine sum_congr rfl fun k _ => ?_
    simp [c, v, P, eval_comp]
  have hm : m ∈ range (2*m+1) := by simp; omega
  have hC : (0:ℝ) < (2*m).choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have hv (k : ℕ) (hk : k ∈ (range (2*m+1)).erase m) : |v k| ≤ B + E := by
    obtain ⟨hk1,hk2⟩ := mem_erase.mp hk
    rw [mem_range] at hk2
    let j := ((k:ℤ)-m).natAbs
    have hj1 : 1 ≤ j := by unfold j; omega
    have hj2 : j ≤ m := by unfold j; omega
    have hj : ((k:ℝ)-m)^2 = ((j^2 : ℕ) : ℝ) := by
      have : ((k:ℤ)-m)^2 = ((j^2 : ℕ) : ℤ) := by
        unfold j; push_cast; rw [sq_abs]
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    have h := he (j^2) (Nat.pow_le_pow_left hj2 2)
    unfold v
    rw [hj]
    have h' := abs_sub_abs_le_abs_sub (p.eval ((j^2 : ℕ) : ℝ)) (f (j^2))
    rw [abs_sub_comm] at h'
    linarith [hb j hj1 hj2]
  have hc (k : ℕ) : |c k| ≤ (2*m).choose m := by
    unfold c
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.choose_le_centralBinom k m)
  have h2 : (2*m).choose m * |v m| ≤ (2*m).choose m * (2*m*(B+E)) := by
    have hs := add_sum_erase _ (fun k => c k * v k) hm
    rw [h1] at hs
    have he : |c m * v m| = (2*m).choose m * |v m| := by
      rw [abs_mul]
      congr 1
      simp [c, abs_mul]
    rw [← he, eq_neg_of_add_eq_zero_left hs, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ ((2*m).choose m * (B+E)) fun k hk => ?_).trans_eq ?_
    · rw [abs_mul]
      exact mul_le_mul (hc k) (hv k hk) (abs_nonneg _) hC.le
    · rw [card_erase_of_mem hm, card_range, nsmul_eq_mul]
      push_cast [Nat.add_sub_cancel]
      ring
  have h3 := le_of_mul_le_mul_left h2 hC
  have h4 := he 0 (Nat.zero_le _)
  have hv0 : v m = p.eval ((0:ℕ):ℝ) := by simp [v]
  rw [hv0] at h3
  have h5 := abs_sub_abs_le_abs_sub (f 0) (p.eval ((0:ℕ):ℝ))
  linarith

theorem geometric_low {b : ℝ} (hb : 2 ≤ b) (r : ℕ) : ∑ i ∈ range r, b^i ≤ b^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ b) r]

theorem geometric_high {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) (r X : ℕ) :
    ∑ i ∈ Ico r X, q^i ≤ 2 * q^r := by
  induction X with
  | zero => simp; positivity
  | succ X ih =>
    rcases Nat.lt_or_ge X r with h | h
    · rw [Ico_eq_empty (by omega)]; simp; positivity
    have hg (Y : ℕ) (hY : r ≤ Y) : ∑ i ∈ Ico r Y, q^i ≤ 2 * q^r - 2 * q^Y := by
      induction Y, hY using Nat.le_induction with
      | base => simp
      | succ Y hY hi =>
        rw [sum_Ico_succ_top hY, pow_succ]
        nlinarith [pow_nonneg hq Y]
    have := hg (X+1) (by omega)
    linarith [pow_nonneg hq (X+1)]

theorem choose_bound {x X i : ℕ} (hx : x ≤ X) {ε : ℝ} (hε : 0 ≤ ε) :
    (x.choose i : ℝ) * (ε*i)^i ≤ (Real.exp 1 * X * ε)^i := by
  have h1 : (x.choose i : ℝ) ≤ (X:ℝ)^i / i.factorial :=
    (Nat.choose_le_pow_div i x).trans (by gcongr)
  have h2 : (i:ℝ)^i / i.factorial ≤ Real.exp 1 ^ i := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg i) i
  calc (x.choose i : ℝ) * (ε*i)^i ≤ (X:ℝ)^i / i.factorial * (ε*i)^i := by gcongr
    _ = (i:ℝ)^i / i.factorial * (X*ε)^i := by rw [mul_pow, mul_pow]; ring
    _ ≤ Real.exp 1 ^ i * (X*ε)^i := by gcongr
    _ = _ := by rw [← mul_pow, mul_assoc]

theorem near_step {G : ℕ → ℕ → ℝ} {X n r : ℕ} {E K ε : ℝ} (hX : 1 ≤ X) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hs : Real.exp 1 * X * ε ≤ 1/2)
    (h1 : ∀ y ≤ X, Smooth X r K ε (fun x => G x y)) (h2 : ∀ s < r, Near X n E (G s)) :
    Near X (n+r) ((2*X)^r*E + 2*K*(Real.exp 1 * X * ε)^r) (fun x => G x x) := by
  classical
  let p (s : ℕ) : ℝ[X] := if h : s < r then (h2 s h).choose else 0
  have hp (s : ℕ) (h : s < r) : (p s).natDegree ≤ n ∧ ∀ x ≤ X, |G s x - (p s).eval (x:ℝ)| ≤ E := by
    unfold p; rw [dite_eq_left h]; exact (h2 s h).choose_spec
  let q (i : ℕ) : ℝ[X] := ∑ s ∈ range (i+1), C ((-1:ℝ)^(i-s) * i.choose s) * p s
  let c (i : ℕ) : ℝ[X] := C ((i.factorial:ℝ)⁻¹) * descPochhammer ℝ i
  have hc (i x : ℕ) : (c i).eval (x:ℝ) = x.choose i := by
    simp only [c, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hd (i x : ℕ) (hi : i < r) (hx : x ≤ X) :
      |Δ_[1]^[i] (fun s => G s x) 0 - (q i).eval (x:ℝ)| ≤ 2^i * E := by
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [q, eval_finsetSum, eval_mul, eval_C]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : (2:ℝ)^i = ∑ s ∈ range (i+1), (i.choose s : ℝ) := by
      exact_mod_cast (Nat.sum_range_choose i).symm
    rw [hb, sum_mul]
    refine sum_le_sum fun s hs => ?_
    have h := (hp s (by have := mem_range.mp hs; omega)).2 x hx
    have he : ((-1:ℤ)^(i-s) * (i.choose s : ℤ)) • G (0 + s • 1) x -
        (-1:ℝ)^(i-s) * i.choose s * (p s).eval (x:ℝ) =
        (-1:ℝ)^(i-s) * i.choose s * (G s x - (p s).eval (x:ℝ)) := by
      rw [zsmul_eq_mul]; push_cast; simp; ring
    rw [he, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ i.choose s)]
    gcongr
  refine ⟨∑ i ∈ range r, c i * q i,?_,fun x hx => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine natDegree_mul_le.trans ?_
    have h1 : (c i).natDegree ≤ i :=
      (natDegree_C_mul_le _ _).trans (by rw [descPochhammer_natDegree])
    have h2 : (q i).natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (natDegree_C_mul_le _ _).trans (hp s (by
        have := mem_range.mp hs; have := mem_range.mp hi; omega)).1
    have := mem_range.mp hi
    omega
  · have hn := shift_eq_sum_fwdDiff_iter 1 (fun s => G s x) x 0
    simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at hn
    let T (i : ℕ) : ℝ := x.choose i * Δ_[1]^[i] (fun s => G s x) 0
    have hn' : G x x = ∑ i ∈ range (X+1+r), T i := by
      rw [hn]
      refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]
      simp
    change |G x x - _| ≤ _
    rw [hn', ← sum_range_add_sum_Ico _ (show r ≤ X+1+r by omega), eval_finsetSum,
      add_sub_right_comm, ← sum_sub_distrib]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum fun i hi => ?_)
        ((sum_mul (range r) (fun i => ((2:ℝ)*X)^i) E).symm.trans_le
          (mul_le_mul_of_nonneg_right (geometric_low (by linarith) r) hE))
      rw [eval_mul, hc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ (X:ℝ)^i * (2^i*E) := by
            refine mul_le_mul ?_ (hd i x (mem_range.mp hi) hx) (abs_nonneg _) (by positivity)
            exact_mod_cast (Nat.choose_le_pow x i).trans (Nat.pow_le_pow_left hx i)
        _ = _ := by rw [mul_pow]; ring
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum fun i hi => ?_)
        ((mul_sum (Ico r (X+1+r)) (fun i => (Real.exp 1 * X * ε)^i) K).symm.trans_le
          ((mul_le_mul_of_nonneg_left (geometric_high (by positivity) hs r _) hK).trans_eq
            (by ring)))
      unfold T
      rw [abs_mul, abs_of_nonneg (by positivity)]
      by_cases hi' : i ≤ X
      · calc _ ≤ (x.choose i : ℝ) * (K * (ε*i)^i) := by
              gcongr; exact h1 x hx i hi' (mem_Ico.mp hi).1
          _ = K * (x.choose i * (ε*i)^i) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (choose_bound hx hε) hK
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp; positivity

/-- Four commuting shifts, moved simultaneously. -/
theorem near_four {F : ℕ → ℕ → ℕ → ℕ → ℝ} {X r : ℕ} {K ε : ℝ} (hX : 1 ≤ X) (hr : r ≤ X)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hs : Real.exp 1 * X * ε ≤ 1/2)
    (h1 : ∀ b ≤ X, ∀ c ≤ X, ∀ d ≤ X, Smooth X r K ε (fun a => F a b c d))
    (h2 : ∀ a ≤ X, ∀ c ≤ X, ∀ d ≤ X, Smooth X r K ε (fun b => F a b c d))
    (h3 : ∀ a ≤ X, ∀ b ≤ X, ∀ d ≤ X, Smooth X r K ε (fun c => F a b c d))
    (h4 : ∀ a ≤ X, ∀ b ≤ X, ∀ c ≤ X, Smooth X r K ε (fun d => F a b c d)) :
    Near X (4*r) (8*K*(2*X)^(3*r)*(Real.exp 1 * X * ε)^r) (fun x => F x x x x) := by
  set η := Real.exp 1 * X * ε
  have hη : 0 ≤ η := by unfold η; positivity
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  set A : ℝ := (2*X)^r
  have hA : 1 ≤ A := one_le_pow₀ (by linarith)
  set e := 2*K*η^r
  have he : 0 ≤ e := by unfold e; positivity
  have n1 (a b c : ℕ) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) : Near X (0+r) (A*0+e) (F a b c) :=
    near_step (G := fun x _ => F a b c x) hX le_rfl hK hε hs (fun _ _ => h4 a ha b hb c hc)
      (fun s _ => ⟨C (F a b c s),by simp,fun _ _ => by simp⟩)
  have n2 (a b : ℕ) (ha : a ≤ X) (hb : b ≤ X) :
      Near X (0+r+r) (A*(A*0+e)+e) (fun c => F a b c c) :=
    near_step (G := fun c d => F a b c d) hX (by positivity) hK hε hs
      (fun d hd => h3 a ha b hb d hd) (fun s h => n1 a b s ha hb (h.le.trans hr))
  have n3 (a : ℕ) (ha : a ≤ X) :
      Near X (0+r+r+r) (A*(A*(A*0+e)+e)+e) (fun b => F a b b b) :=
    near_step (G := fun b c => F a b c c) hX (by positivity) hK hε hs
      (fun c hc => h2 a ha c hc c hc) (fun s h => n2 a s ha (h.le.trans hr))
  have n4 := near_step (G := fun a b => F a b b b) hX (by positivity) hK hε hs
      (fun b hb => h1 b hb b hb b hb) (fun s h => n3 s (h.le.trans hr))
  refine n4.mono (by omega) ?_
  have h3A : (2*(X:ℝ))^(3*r) = A^3 := by unfold A; rw [← pow_mul, mul_comm r 3]
  rw [h3A]
  have : 8*K*A^3*η^r = 4*(A^3*e) := by unfold e; ring
  rw [this]
  have a1 : e ≤ A^3*e := le_mul_of_one_le_left he (one_le_pow₀ hA)
  have a2 : A*e ≤ A^3*e := by gcongr; exact le_self_pow₀ hA (by norm_num)
  have a3 : A^2*e ≤ A^3*e := by gcongr; norm_num
  change A*(A*(A*(A*0+e)+e)+e)+e ≤ _
  linarith [show A*(A*(A*(A*0+e)+e)+e)+e = A^3*e + A^2*e + A*e + e by ring]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
