module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Mean
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-! The covariance bound for real vertex weights and its second-order term at
zero field, dimer-hit/color-wick.md, lines 301–330, and
uniform-phase-diagram/center/sign.md, lines 46–56. The moments with zero, one and
two factors of the signed form are the first coefficients of the moments in a
field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset Filter Asymptotics
open scoped ComplexConjugate Topology

variable {ι : Type*}

/-- The vertex below a vertex of either copy. -/
def base : ι ⊕ ι → ι := Sum.elim id id

variable [DecidableEq ι]

/-- Matchings of both copies with real weights. -/
def double (b : ι → ℝ) (C : ι → ι → ℝ) : Finset (ι ⊕ ι) → ℝ :=
  matching (fun s => b (base s)) (fun s t => C (base s) (base t))

section Limit

variable {α : Type*} {l : Filter α}

theorem tendsto_matching {κ : Type*} [DecidableEq κ] {b : κ → ℝ} {Q : κ → κ → ℝ}
    {b' : α → κ → ℝ} {Q' : α → κ → κ → ℝ} (hb : ∀ s, Tendsto (fun n => b' n s) l (𝓝 (b s)))
    (hQ : ∀ s t, Tendsto (fun n => Q' n s t) l (𝓝 (Q s t))) (S : Finset κ) :
    Tendsto (fun n => matching (b' n) (Q' n) S) l (𝓝 (matching b Q S)) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | h
    · simpa only [matching_empty] using tendsto_const_nhds
    have hc := card_erase_lt_of_mem h.choose_spec
    simp only [matching_choose h, resolve]
    exact ((hb _).mul (ih _ hc _ rfl)).add (tendsto_finsetSum _ fun t _ =>
      (hQ _ t).mul (ih _ ((card_erase_le).trans_lt hc) _ rfl))

theorem tendsto_trail {q : ι → ι → ℝ} {φ : Finset ι → ℝ} {q' : α → ι → ι → ℝ}
    {φ' : α → Finset ι → ℝ} (hq : ∀ s t, Tendsto (fun n => q' n s t) l (𝓝 (q s t)))
    (hφ : ∀ T, Tendsto (fun n => φ' n T) l (𝓝 (φ T))) (j : ι) (S : Finset ι) (i : ι) :
    Tendsto (fun n => trail (q' n) j (φ' n) S i) l (𝓝 (trail q j φ S i)) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S i with
  | _ n ih =>
    subst hn
    simp only [trail_eq _ j _ S i, smul_eq_mul]
    exact ((hq i j).mul (hφ S)).add (tendsto_finsetSum _ fun x hx =>
      (hq i x).mul (ih _ (card_erase_lt_of_mem hx) _ _ rfl))

theorem isBigO_trail {q : ι → ι → ℝ} {φ : α → Finset ι → ℝ} {g : α → ℝ}
    (hφ : ∀ T, (fun n => φ n T) =O[l] g) (j : ι) (S : Finset ι) (i : ι) :
    (fun n => trail q j (φ n) S i) =O[l] g := by
  induction hn : S.card using Nat.strong_induction_on generalizing S i with
  | _ n ih =>
    subst hn
    simp only [trail_eq _ j _ S i, smul_eq_mul]
    exact ((hφ S).const_mul_left _).add (IsBigO.fun_sum fun x hx =>
      (ih _ (card_erase_lt_of_mem hx) _ _ rfl).const_mul_left _)

end Limit

variable [Fintype ι] {S : Finset ι} {i j : ι} {C : ι → ι → ℝ}

/-- The covariance bound for a finite sum of nonnegative rank-one matrices. -/
theorem double_blend_le (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) {L : List (ι → ℝ)}
    (hL : ∀ y ∈ L, ∀ s, 0 ≤ y s) (hLt : ∀ y ∈ L, y i = y j) {b : ι → ℝ} (hb : b i = b j)
    (hF : 0 < double b (blend L) (S.disjSum S)) :
    double b (blend L) (S.disjSum S) * (double b (blend L) ((insert i S).disjSum (insert i S)) +
        double b (blend L) (S.disjSum (insert i (insert j S))) -
          trail (fun s t => 2 * blend L s t) j (fun T => double b (blend L) (T.disjSum T)) S i) ≤
      2 * double b (blend L) (S.disjSum (insert i S)) ^ 2 := by
  have hc : ∀ s t : ι ⊕ ι, blend L (base s) (base t) = blend L (base t) (base s) :=
    fun s t => blend_comm L _ _
  let β : ι → ℂ := fun s => b s
  let Q : ι → ι → ℂ := fun s t => blend L s t
  have hf (T) : form β Q (blend L) T = (double b (blend L) T : ℂ) := by
    have h := matching_map (b := fun s : ι ⊕ ι => b (base s)) Complex.ofRealHom hc T
    have h1 : mirror β = fun s => Complex.ofRealHom (b (base s)) := by
      funext s
      rcases s with s | s <;> simp [mirror, β, base]
    have h2 : bridge Q (blend L) = fun s t => Complex.ofRealHom (blend L (base s) (base t)) := by
      funext s t
      rcases s with s | s <;> rcases t with t | t <;> simp [bridge, Q, base]
    rw [form, h1, h2, h]
    rfl
  set F := double b (blend L) (S.disjSum S) with hFd
  set U := double b (blend L) (S.disjSum (insert i S)) with hUd
  have hr : residual S i (U / F) (form β Q (blend L)) = 0 := by
    change (form β Q (blend L) _).re - U / F * (form β Q (blend L) _).re = 0
    rw [hf, hf, Complex.ofReal_re, Complex.ofReal_re, ← hFd, ← hUd]
    field_simp
    ring
  have hblend (t : ι) : blend L i t = blend L j t := by
    clear hF hFd hUd hf hr hc
    induction L with
    | nil => rfl
    | cons y L ih =>
      simp only [blend]
      rw [ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
        (fun z hz => hLt z (List.mem_cons_of_mem _ hz)), hLt y List.mem_cons_self]
  have h := excess_nonpos (q := fun s t => 2 * blend L s t) hi hj hij (U / F) hL hLt (β := β)
    (Q := Q) (fun s t => by simp only [Q, blend_comm L s t]) (fun s t => by
      have := blend_nonneg hL s t
      simp only [Q, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]
      linarith) (by simp only [β, hb]) (fun t => by simp only [Q, hblend t]) hr
  change (_ : ℂ).re - _ - trail _ j (fun T => (form β Q (blend L) (T.disjSum T)).re) S i ≤ 0 at h
  simp only [hf, Complex.add_re, Complex.ofReal_re] at h
  rw [← hUd] at h
  have h1 := mul_le_mul_of_nonneg_left h hF.le
  have h2 : F * (2 * (U / F) * U) = 2 * U ^ 2 := by
    field_simp
  rw [mul_zero, mul_sub, mul_sub, h2] at h1
  rw [mul_sub]
  linarith

/-- The covariance bound for a limit of such matrices. -/
theorem double_le (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) {L : ℕ → List (ι → ℝ)}
    (hL : ∀ n, ∀ y ∈ L n, ∀ s, 0 ≤ y s) (hLt : ∀ n, ∀ y ∈ L n, y i = y j)
    (hC : ∀ s t, Tendsto (fun n => blend (L n) s t) atTop (𝓝 (C s t))) {b : ι → ℝ} (hb : b i = b j)
    (hF : 0 < double b C (S.disjSum S)) :
    double b C (S.disjSum S) * (double b C ((insert i S).disjSum (insert i S)) +
        double b C (S.disjSum (insert i (insert j S))) -
          trail (fun s t => 2 * C s t) j (fun T => double b C (T.disjSum T)) S i) ≤
      2 * double b C (S.disjSum (insert i S)) ^ 2 := by
  have hd (T) : Tendsto (fun n => double b (blend (L n)) T) atTop (𝓝 (double b C T)) :=
    tendsto_matching (b' := fun _ s => b (base s))
      (Q' := fun n s t => blend (L n) (base s) (base t)) (fun _ => tendsto_const_nhds)
      (fun s t => hC _ _) T
  refine le_of_tendsto_of_tendsto ((hd _).mul (((hd _).add (hd _)).sub (tendsto_trail
    (fun s t => (hC s t).const_mul 2) (fun T => hd _) j S i))) (((hd _).pow 2).const_mul 2) ?_
  filter_upwards [(hd (S.disjSum S)).eventually (lt_mem_nhds hF)] with n hn
  exact double_blend_le hi hj hij (hL n) (hLt n) hb hn

/-- The second-order term of the covariance bound at zero field. -/
theorem second_order (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) {L : ℕ → List (ι → ℝ)}
    (hL : ∀ n, ∀ y ∈ L n, ∀ s, 0 ≤ y s) (hLt : ∀ n, ∀ y ∈ L n, y i = y j)
    (hC : ∀ s t, Tendsto (fun n => blend (L n) s t) atTop (𝓝 (C s t))) (hCs : ∀ s t, C s t = C t s)
    {b : ι → ℝ} (hb : b i = b j) {e₀ e₁ e₂ : Finset (ι ⊕ ι) → ℝ}
    (h₀ : ∀ s T, s ∉ T → e₀ (insert s T) = ∑ t ∈ T, C (base s) (base t) * e₀ (T.erase t))
    (h₁ : ∀ s T, s ∉ T → e₁ (insert s T) = b (base s) * e₀ T +
      ∑ t ∈ T, C (base s) (base t) * e₁ (T.erase t))
    (h₂ : ∀ s T, s ∉ T → e₂ (insert s T) = b (base s) * e₁ T +
      ∑ t ∈ T, C (base s) (base t) * e₂ (T.erase t))
    (hpos : 0 < e₀ ∅) (hF : 0 < e₀ (S.disjSum S)) (hU : e₀ (S.disjSum (insert i S)) = 0)
    (hA₀ : e₀ ((insert i S).disjSum (insert i S)) + e₀ (S.disjSum (insert i (insert j S))) =
      trail (fun s t => 2 * C s t) j (fun T => e₀ (T.disjSum T)) S i)
    (hA₁ : e₁ ((insert i S).disjSum (insert i S)) + e₁ (S.disjSum (insert i (insert j S))) =
      trail (fun s t => 2 * C s t) j (fun T => e₁ (T.disjSum T)) S i) :
    e₀ (S.disjSum S) * (e₂ ((insert i S).disjSum (insert i S)) +
        e₂ (S.disjSum (insert i (insert j S))) -
          trail (fun s t => 2 * C s t) j (fun T => e₂ (T.disjSum T)) S i) ≤
      2 * e₁ (S.disjSum (insert i S)) ^ 2 := by
  let P (τ : ℝ) := double (fun s => τ * b s) C
  let E (τ : ℝ) (T : Finset (ι ⊕ ι)) : ℝ := e₀ T + τ * e₁ T + τ ^ 2 * e₂ T
  have hCs' : ∀ s t : ι ⊕ ι, C (base s) (base t) = C (base t) (base s) := fun s t => hCs _ _
  have hE (T) : Continuous fun τ => E τ T := by
    simp only [E]
    fun_prop
  have hPc (T) : Continuous fun τ => P τ T := continuous_iff_continuousAt.mpr fun τ =>
    tendsto_matching (b' := fun τ s => τ * b (base s))
      (Q' := fun _ s t => C (base s) (base t))
      (fun s => (tendsto_id (α := ℝ) (x := 𝓝 τ)).mul_const _) (fun _ _ => tendsto_const_nhds) T
  let R (τ : ℝ) (T : Finset (ι ⊕ ι)) : ℝ := E τ T - P τ T * E τ ∅
  have hR (T) : (fun τ => R τ T) =O[𝓝 0] fun τ : ℝ => τ ^ 3 := by
    induction hn : T.card using Nat.strong_induction_on generalizing T with
    | _ n ih =>
      subst hn
      rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · have : (fun τ => R τ ∅) = fun _ => 0 := by
          funext τ
          simp only [R, P, double, matching_empty, one_mul, sub_self]
        rw [this]
        exact isBigO_zero _ _
      · obtain ⟨T', hsT, rfl⟩ : ∃ T', s ∉ T' ∧ insert s T' = T :=
          ⟨T.erase s, notMem_erase s T, insert_erase hs⟩
        have hc : T'.card < (insert s T').card := by rw [card_insert_of_notMem hsT]; omega
        have he : (fun τ => R τ (insert s T')) = fun τ => τ * b (base s) * R τ T' +
            ∑ t ∈ T', C (base s) (base t) * R τ (T'.erase t) - τ ^ 3 * (b (base s) * e₂ T') := by
          funext τ
          have hP : P τ (insert s T') = _ :=
            matching_insert (b := fun s : ι ⊕ ι => τ * b (base s)) hCs' hsT
          simp only [R, E]
          rw [hP, h₀ s T' hsT, h₁ s T' hsT, h₂ s T' hsT]
          change _ - (τ * b (base s) * P τ T' + ∑ t ∈ T', C (base s) (base t) * P τ (T'.erase t)) *
            _ = _
          simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul, mul_sum, add_mul]
          have a1 (f : ι ⊕ ι → ℝ) : ∑ t ∈ T', τ * (C (base s) (base t) * f t) =
              ∑ t ∈ T', C (base s) (base t) * (τ * f t) :=
            sum_congr rfl fun _ _ => by ring
          have a2 (f : ι ⊕ ι → ℝ) : ∑ t ∈ T', τ ^ 2 * (C (base s) (base t) * f t) =
              ∑ t ∈ T', C (base s) (base t) * (τ ^ 2 * f t) :=
            sum_congr rfl fun _ _ => by ring
          rw [a1, a2]
          simp only [mul_assoc]
          ring
        rw [he]
        have h3 : (fun τ : ℝ => τ * b (base s)) =O[𝓝 0] fun _ => (1:ℝ) :=
          ((continuous_id.mul continuous_const).tendsto 0).isBigO_one ℝ
        have h4 : (fun τ => τ * b (base s) * R τ T') =O[𝓝 0] fun τ : ℝ => τ ^ 3 := by
          simpa using h3.mul (ih _ hc T' rfl)
        refine (h4.add (IsBigO.fun_sum fun t _ =>
          (ih _ ((card_erase_le).trans_lt hc) _ rfl).const_mul_left _)).sub ?_
        simpa [mul_comm] using (isBigO_refl (fun τ : ℝ => τ ^ 3) (𝓝 0)).const_mul_left (b (base s) * e₂ T')
  have hE1 (T) : (fun τ => E τ T) =O[𝓝 0] fun _ => (1:ℝ) := ((hE T).tendsto 0).isBigO_one ℝ
  let X (τ : ℝ) (T : Finset (ι ⊕ ι)) : ℝ := P τ T * E τ ∅
  have hX1 (T) : (fun τ => X τ T) =O[𝓝 0] fun _ => (1:ℝ) :=
    (((hPc T).mul (hE ∅)).tendsto 0).isBigO_one ℝ
  let q : ι → ι → ℝ := fun s t => 2 * C s t
  let G (f : Finset (ι ⊕ ι) → ℝ) : ℝ := f ((insert i S).disjSum (insert i S)) +
    f (S.disjSum (insert i (insert j S))) - trail q j (fun T => f (T.disjSum T)) S i
  have hG (f g : Finset (ι ⊕ ι) → ℝ) (c : ℝ) : G (fun T => f T + c * g T) = G f + c * G g := by
    have h1 := trail_add q j (fun T => f (T.disjSum T)) (fun T => c * g (T.disjSum T)) S i
    have h2 := trail_smul q j c (fun T => g (T.disjSum T)) S i
    simp only [smul_eq_mul] at h2
    simp only [G, h1, h2]
    ring
  have hGE (τ) : G (E τ) = τ ^ 2 * G e₂ := by
    have h1 : G e₀ = 0 := sub_eq_zero.mpr hA₀
    have h2 : G e₁ = 0 := sub_eq_zero.mpr hA₁
    simp only [E]
    rw [hG (fun T => e₀ T + τ * e₁ T) e₂, hG e₀ e₁, h1, h2]
    ring
  have hGX (τ) : G (X τ) = E τ ∅ * G (P τ) := by
    have := hG (fun _ => 0) (P τ) (E τ ∅)
    have h0 : G (fun _ => 0) = 0 := by
      have h1 := hG (fun _ => 0) (fun _ => 0) 1
      simp only [mul_zero, add_zero, one_mul] at h1
      linarith
    rw [h0] at this
    simp only [zero_add] at this
    rw [← this]
    simp only [X, mul_comm]
  have hGR : (fun τ => G (E τ) - G (X τ)) =O[𝓝 0] fun τ : ℝ => τ ^ 3 := by
    have : (fun τ => G (E τ) - G (X τ)) = fun τ => G (R τ) := by
      funext τ
      have := hG (E τ) (X τ) (-1)
      have e : (fun T => E τ T + -1 * X τ T) = R τ := by
        funext T
        simp only [R, X]
        ring
      rw [e] at this
      rw [this]
      ring
    rw [this]
    exact ((hR _).add (hR _)).sub (isBigO_trail (fun T => hR _) j S i)
  set F₀ := e₀ (S.disjSum S) with hF₀
  set U₁ := e₁ (S.disjSum (insert i S)) with hU₁
  let fF := S.disjSum S
  let fU := S.disjSum (insert i S)
  let D (τ : ℝ) := E τ fF * G (E τ) - 2 * E τ fU ^ 2
  let D' (τ : ℝ) := X τ fF * G (X τ) - 2 * X τ fU ^ 2
  have hGE1 : (fun τ => G (E τ)) =O[𝓝 0] fun _ => (1:ℝ) := by
    simp only [hGE]
    exact (((continuous_pow 2).mul continuous_const).tendsto 0).isBigO_one ℝ
  have hDD : (fun τ => D τ - D' τ) =O[𝓝 0] fun τ : ℝ => τ ^ 3 := by
    have e : (fun τ => D τ - D' τ) = fun τ => R τ fF * G (E τ) + X τ fF * (G (E τ) - G (X τ)) -
        2 * (R τ fU * (E τ fU + X τ fU)) := by
      funext τ
      simp only [D, D', R, X]
      ring
    rw [e]
    have a1 := (hR fF).mul hGE1
    have a2 := (hX1 fF).mul hGR
    have a3 := ((hR fU).mul ((hE1 fU).add (hX1 fU))).const_mul_left 2
    simp only [mul_one, one_mul] at a1 a2 a3
    exact (a1.add a2).sub a3
  have hD (τ) : D τ = τ ^ 2 * (F₀ * G e₂ - 2 * U₁ ^ 2) + τ ^ 3 * ((e₁ fF + τ * e₂ fF) * G e₂ -
      4 * U₁ * e₂ fU - 2 * τ * e₂ fU ^ 2) := by
    have h1 : E τ fU = τ * U₁ + τ ^ 2 * e₂ fU := by
      simp only [E, fU]
      rw [hU, zero_add]
    simp only [D]
    rw [hGE, h1]
    simp only [E, fF]
    ring
  have hP0 : 0 < P 0 fF := by
    have h1 : R 0 fF = 0 := by
      obtain ⟨c, hc⟩ := (hR fF).bound
      have := hc.self_of_nhds
      simpa using this
    have h2 : E 0 fF = F₀ := by simp [E, fF, hF₀]
    have h3 : E 0 ∅ = e₀ ∅ := by simp [E]
    simp only [R] at h1
    rw [h2, h3, sub_eq_zero] at h1
    exact pos_of_mul_pos_left (h1 ▸ hF) hpos.le
  have hD' : ∀ᶠ τ in 𝓝 (0:ℝ), D' τ ≤ 0 := by
    filter_upwards [((hPc fF).tendsto 0).eventually (lt_mem_nhds hP0)] with τ hτ
    have h1 := double_le hi hj hij hL hLt hC (b := fun s => τ * b s) (by simp only [hb]) hτ
    have h2 : D' τ = E τ ∅ ^ 2 * (P τ fF * G (P τ) - 2 * P τ fU ^ 2) := by
      simp only [D']
      rw [hGX]
      simp only [X]
      ring
    rw [h2]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h1)
  change F₀ * G e₂ ≤ 2 * U₁ ^ 2
  rw [← sub_nonpos]
  set z := F₀ * G e₂ - 2 * U₁ ^ 2 with hz
  let k (τ : ℝ) := (e₁ fF + τ * e₂ fF) * G e₂ - 4 * U₁ * e₂ fU - 2 * τ * e₂ fU ^ 2
  have hk : Continuous k := by simp only [k]; fun_prop
  obtain ⟨c, hc⟩ := hDD.bound
  have hev : ∀ᶠ τ in 𝓝[>] (0:ℝ), z ≤ τ * (c - k τ) := by
    filter_upwards [nhdsWithin_le_nhds hD', nhdsWithin_le_nhds hc, self_mem_nhdsWithin]
      with τ h1 h2 h3
    have h3' : 0 < τ := h3
    have h4 : D τ ≤ c * τ ^ 3 := by
      have h5 := (le_abs_self _).trans h2
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < τ ^ 3)] at h5
      linarith
    rw [hD τ] at h4
    have h6 : τ ^ 2 * z ≤ τ ^ 2 * (τ * (c - k τ)) := by
      have : τ ^ 2 * (τ * (c - k τ)) = c * τ ^ 3 - τ ^ 3 * k τ := by ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  have hl : Tendsto (fun τ : ℝ => τ * (c - k τ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun τ : ℝ => τ * (c - k τ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hl hev

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
