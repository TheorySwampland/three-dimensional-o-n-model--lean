module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Algebra

/-! The cumulants in a state with a density of nearly full mass are close to those without it, and
the tables corrected to the third order have small second moments, slow/start.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset MeasureTheory
open Table.Partition Table.Partition.Series
open Tensor (joint)

variable {Ω V J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- The means of the Appell tables without a report. -/
def drift (μ : Measure Ω) (g : Ω → ℝ) (Q : V → Ω → ℝ) : Family J V := fun _ y =>
  tilted μ g (removed (fun _ => True) (state μ) Q y)

omit [Fintype V] [DecidableEq V] [Fintype J] in
/-- The change of the cumulants is the logarithm of the means of the Appell tables. -/
theorem drift_eq [Fintype V] {g : Ω → ℝ} (hg : Density μ g) {Q : V → Ω → ℝ} (hQ : ∀ v, Tame (Q v))
    [Fintype J] [Nonempty J] (x : J → V) : joint (tilted μ g) Q x - joint (state μ) Q x =
      loga (fun B => (drift μ g Q : Family J V) B fun i : {i // i ∈ B} => x i) univ := by
  let f (i : J) := Q (x i)
  have h := loga_expo (cumul (tilted μ g) f - cumul (state μ) f) (univ_nonempty (α := J))
  refine h.symm.trans ?_
  refine congrArg (fun m : Series J ℝ => loga m univ) (funext fun B => ?_)
  rw [← mean_change (hg.linear hQ J x) hg.one]
  refine congrArg (tilted μ g) (funext fun ω => ?_)
  rw [← removed_block]
  congr 1

/-- The slots of a partition of all slots. -/
def sorted (π : Finpartition (univ : Finset J)) : (Σ A : π.parts, {i // i ∈ A.1}) ≃ J :=
  π.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv mem_univ)

omit [DecidableEq V] in
theorem size_act_part (π : Finpartition (univ : Finset J)) (M : J → V → V → ℝ) (K : Family J V) :
    size (act M fun x : J → V => ∏ A ∈ π.parts, K A fun i => x i) =
      ∏ A ∈ π.parts, size (act (fun i : {i // i ∈ A} => M i) (K A)) := by
  have e : (act M fun x : J → V => ∏ A ∈ π.parts, K A fun i => x i) = fun x : J → V =>
      ∏ A : π.parts, act (fun i : {i // i ∈ A.1} => M i) (K A.1) fun i => x i := by
    funext x
    refine Eq.trans (congrFun (congrArg (act M) (funext fun y => ?_)) x)
      (act_tensor (sorted π) M (fun A : π.parts => K A.1) x)
    exact (prod_coe_sort π.parts fun A => K A fun i => y i).symm
  rw [e]
  refine (size_tensor (sorted π) fun A : π.parts => act (fun i : {i // i ∈ A.1} => M i) (K A.1)).trans ?_
  exact prod_coe_sort π.parts fun A => size (act (fun i : {i // i ∈ A} => M i) (K A))

/-- The change of the cumulants in the square norm. -/
theorem shift_size {g : Ω → ℝ} (hg : Density μ g) {Q : V → Ω → ℝ} (hQ : ∀ v, Tame (Q v))
    {χ : V → ℝ} {t θ : ℝ} {m k : ℕ} (h : Small (state μ) Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    {ε : ℝ} (hε : 2 * √(1 - ∫ ω, g ω ∂μ) ≤ ε) (hε1 : ε ≤ 1) (mark : J → Bool) [Nonempty J]
    (hm : 2 * Fintype.card J ≤ m) (hk : 2 * marks mark ≤ k) :
    size (act (slots χ mark) fun x => joint (tilted μ g) Q x - joint (state μ) Q x) ≤
      ε * ((2 * Fintype.card J : ℝ) ^ (3 * Fintype.card J) * ∏ i, fac t θ mark i) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  set s := Fintype.card J with hs
  have hs1 : 1 ≤ s := Fintype.card_pos
  have hs1' : (1:ℝ) ≤ s := by exact_mod_cast hs1
  have hf (i : J) := fac_nonneg ht hθ mark i
  let a (π : Finpartition (univ : Finset J)) : ℝ := (-1) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : ℝ)
  have e : (act (slots χ mark) fun x => joint (tilted μ g) Q x - joint (state μ) Q x) = fun x =>
      ∑ π : Finpartition (univ : Finset J), a π *
        act (slots χ mark) (fun x : J → V => ∏ A ∈ π.parts, drift μ g Q A fun i => x i) x := by
    have e1 : (fun x : J → V => joint (tilted μ g) Q x - joint (state μ) Q x) = fun x =>
        ∑ π : Finpartition (univ : Finset J), a π * ∏ A ∈ π.parts, drift μ g Q A fun i => x i :=
      funext fun x => drift_eq hg hQ x
    rw [e1]
    funext x
    rw [act_sum]
    refine sum_congr rfl fun π _ => ?_
    simp only [act, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [e]
  have hpart (π : Finpartition (univ : Finset J)) : size (act (slots χ mark)
      fun x : J → V => ∏ A ∈ π.parts, drift μ g Q A fun i => x i) ≤
        ε * ((2 * s : ℝ) ^ s * ∏ i, fac t θ mark i) := by
    rw [size_act_part]
    have h1 (A) (hA : A ∈ π.parts) : size (act (fun i : {i // i ∈ A} => slots χ mark i)
        (drift μ g Q A)) ≤ ε * ∏ i ∈ A, (2 * s * fac t θ mark i) := by
      have hne : Nonempty {i // i ∈ A} := by
        obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hA
        exact ⟨⟨i, hi⟩⟩
      have hc : Fintype.card {i // i ∈ A} = #A := Fintype.card_coe A
      have hA' : #A ≤ s := card_le_univ A
      have h2 := appell_mean (J := {i // i ∈ A}) hg hQ h ht hθ (fun i => mark i) (by omega)
        ((Nat.mul_le_mul_left 2 (marks_part mark A)).trans hk)
      have e2 : ∏ i : {i // i ∈ A}, fac t θ (fun i : {i // i ∈ A} => mark i) i =
          ∏ i ∈ A, fac t θ mark i := prod_coe_sort A (fac t θ mark)
      rw [e2, hc] at h2
      have h3 : 0 ≤ ∏ i ∈ A, fac t θ mark i := prod_nonneg fun i _ => hf i
      refine h2.trans (mul_le_mul hε ?_ (by positivity) hε0)
      rw [prod_mul_distrib, prod_const]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) h3
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA') two_pos.le
    refine (prod_le_prod₀ (fun A _ => size_nonneg _) h1).trans ?_
    rw [prod_mul_distrib, prod_const, prod_part π, prod_mul_distrib, prod_const, card_univ]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (prod_nonneg fun i _ => hf i))
    exact pow_le_of_le_one hε0 hε1 (card_pos.2 (π.parts_nonempty univ_nonempty.ne_empty)).ne'
  refine (size_sum _ _).trans ?_
  have h4 (π : Finpartition (univ : Finset J)) : size (fun x => a π * act (slots χ mark)
      (fun x : J → V => ∏ A ∈ π.parts, drift μ g Q A fun i => x i) x) ≤
        (s:ℝ) ^ s * (ε * ((2 * s : ℝ) ^ s * ∏ i, fac t θ mark i)) := by
    have h5 : |a π| ≤ (s:ℝ) ^ s := by
      have h6 : #π.parts ≤ s := by rw [hs, ← card_univ]; exact π.card_parts_le_card
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact_mod_cast ((Nat.factorial_le (by omega)).trans (Nat.factorial_le_pow s))
    have e3 : size (fun x => a π * act (slots χ mark)
        (fun x : J → V => ∏ A ∈ π.parts, drift μ g Q A fun i => x i) x) = |a π| *
          size (act (slots χ mark) fun x : J → V => ∏ A ∈ π.parts, drift μ g Q A fun i => x i) := by
      rw [← size_const_mul (abs_nonneg _)]
      simp only [size, mul_pow, sq_abs]
    rw [e3]
    exact mul_le_mul h5 (hpart π) (size_nonneg _) (by positivity)
  refine (sum_le_sum fun π _ => h4 π).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h7 := card_partition_le (univ : Finset J)
  rw [card_univ, ← hs] at h7
  have h8 : 0 ≤ ∏ i, fac t θ mark i := prod_nonneg fun i _ => hf i
  calc _ ≤ (s:ℝ) ^ s * ((s:ℝ) ^ s * (ε * ((2 * s : ℝ) ^ s * ∏ i, fac t θ mark i))) :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ ≤ (2 * s : ℝ) ^ s * ((2 * s : ℝ) ^ s * (ε * ((2 * s : ℝ) ^ s * ∏ i, fac t θ mark i))) := by
        gcongr <;> linarith
    _ = _ := by rw [show 3 * s = s + s + s by ring, pow_add, pow_add]; ring

omit [DecidableEq J] in
theorem fac_mul (c t θ : ℝ) (mark : J → Bool) :
    ∏ i, fac (c * t) θ mark i = c ^ Fintype.card J * ∏ i, fac t θ mark i := by
  have e (i : J) : fac (c * t) θ mark i = c * fac t θ mark i := by
    unfold fac; split_ifs <;> ring
  simp only [e, prod_mul_distrib, prod_const, card_univ]

/-- The cumulants in the state with a density are as small as those without it. -/
theorem Small.shift {g : Ω → ℝ} (hg : Density μ g) {Q : V → Ω → ℝ} (hQ : ∀ v, Tame (Q v))
    {χ : V → ℝ} {t θ : ℝ} {m m' k k' : ℕ} (h : Small (state μ) Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hε : 2 * √(1 - ∫ ω, g ω ∂μ) ≤ 1) (hm : 2 * m' ≤ m) (hm3 : 3 ≤ m')
    (hk : 2 * k' ≤ k) : Small (tilted μ g) Q χ (2 * (2 * m' : ℝ) ^ 3 * t) θ m' k' := by
  have hm0 : (3:ℝ) ≤ m' := by exact_mod_cast hm3
  have key (J : Type) [Fintype J] [DecidableEq J] (h1 : 1 ≤ Fintype.card J)
      (h2 : Fintype.card J ≤ m') (mark : J → Bool) (hq : marks mark ≤ k') :
      (∏ i, fac t θ mark i) + size (act (slots χ mark) fun x =>
        joint (tilted μ g) Q x - joint (state μ) Q x) ≤
          ∏ i, fac (2 * (2 * m' : ℝ) ^ 3 * t) θ mark i := by
    have : Nonempty J := Fintype.card_pos_iff.1 h1
    have hf : 0 ≤ ∏ i, fac t θ mark i := prod_nonneg fun i _ => fac_nonneg ht hθ mark i
    have h3 := shift_size hg hQ h ht hθ hε le_rfl mark (by omega) (by omega)
    rw [one_mul] at h3
    rw [fac_mul]
    set s := Fintype.card J
    have h4 : (2 * s : ℝ) ^ (3 * s) ≤ ((2 * m' : ℝ) ^ 3) ^ s := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _) _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) two_pos.le
    have h5 : 1 ≤ ((2 * m' : ℝ) ^ 3) ^ s := one_le_pow₀ (one_le_pow₀ (by linarith))
    have h6 : (2:ℝ) ≤ 2 ^ s := le_self_pow₀ one_le_two (by omega)
    calc _ ≤ (∏ i, fac t θ mark i) + (2 * s : ℝ) ^ (3 * s) * ∏ i, fac t θ mark i :=
          add_le_add le_rfl h3
      _ ≤ 2 * ((2 * m' : ℝ) ^ 3) ^ s * ∏ i, fac t θ mark i := by nlinarith
      _ ≤ 2 ^ s * ((2 * m' : ℝ) ^ 3) ^ s * ∏ i, fac t θ mark i := by gcongr
      _ = _ := by rw [← mul_pow (2:ℝ) ((2 * m' : ℝ) ^ 3) s]
  have e (J : Type) [Fintype J] [DecidableEq J] (mark : J → Bool) :
      act (slots χ mark) (joint (tilted μ g) Q) = fun x => act (slots χ mark) (joint (state μ) Q) x +
        act (slots χ mark) (fun x => joint (tilted μ g) Q x - joint (state μ) Q x) x := by
    funext x
    simp only [act, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  constructor
  · intro J _ _ h2 h3 mark hq s _ hs hs'
    rw [e]
    have h4 := isCross_four.add (h.four J h2 h3 mark (by omega) s hs hs') (isCross_four.bending s
      (act (slots χ mark) fun x => joint (tilted μ g) Q x - joint (state μ) Q x))
    exact four_mono h4 (key J (by omega) (by omega) mark hq)
  · intro J _ _ h4 h5 mark hq
    rw [e]
    have h6 := size_add (act (slots χ mark) (joint (state μ) Q))
      (act (slots χ mark) fun x => joint (tilted μ g) Q x - joint (state μ) Q x)
    have h7 := h.high J h4 (by omega) mark (by omega)
    have h8 := key J (by omega) h5 mark hq
    linarith

/-- The cumulants without a report after the removal of the low cumulants with the density. -/
theorem Small.rest {g : Ω → ℝ} (hg : Density μ g) {Q : V → Ω → ℝ} (hQ : ∀ v, Tame (Q v))
    {χ : V → ℝ} {t θ : ℝ} {m m' k k' : ℕ} (h : Small (state μ) Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hε : 2 * √(1 - ∫ ω, g ω ∂μ) ≤ 1) (hm : 2 * m' ≤ m) (hm3 : 3 ≤ m') (hk : 2 * k' ≤ k)
    (mark : J → Bool) (hq : marks mark ≤ k') (hJ : Fintype.card J ≤ m') (A : Finset J)
    (hA : A.Nonempty) : (((kept (fun _ => True) (state μ) Q).add
      (kept (fun n => n ≤ 3) (tilted μ g) Q).neg : Family J V).act (slots χ mark)).mass A ≤
        ∏ i ∈ A, fac (2 * (2 * m' : ℝ) ^ 3 * t) θ mark i := by
  have hc : Fintype.card {i // i ∈ A} = #A := Fintype.card_coe A
  have hA' : #A ≤ Fintype.card J := card_le_univ A
  have h0 := card_pos.2 hA
  have hq' := marks_part mark A
  have hne : Nonempty {i // i ∈ A} := Fintype.card_pos_iff.1 (by omega)
  have hf : 0 ≤ ∏ i : {i // i ∈ A}, fac t θ (fun i : {i // i ∈ A} => mark i) i :=
    prod_nonneg fun i _ => fac_nonneg ht hθ _ i
  have hm0 : (3:ℝ) ≤ m' := by exact_mod_cast hm3
  have e2 : ∏ i ∈ A, fac (2 * (2 * m' : ℝ) ^ 3 * t) θ mark i =
      ∏ i : {i // i ∈ A}, fac (2 * (2 * m' : ℝ) ^ 3 * t) θ (fun i : {i // i ∈ A} => mark i) i :=
    (prod_coe_sort A (fac (2 * (2 * m' : ℝ) ^ 3 * t) θ mark)).symm
  rw [e2, fac_mul, hc, Family.mass, Family.act]
  by_cases h3 : #A ≤ 3
  · have e1 : ((kept (fun _ => True) (state μ) Q).add
        (kept (fun n => n ≤ 3) (tilted μ g) Q).neg : Family J V) A =
          fun y => -(joint (tilted μ g) Q y - joint (state μ) Q y) := by
      funext y
      change (if True then joint (state μ) Q y else 0) + -(if #A ≤ 3 then joint (tilted μ g) Q y else 0) = _
      rw [ite_eq_left trivial, ite_eq_left h3]; ring
    have e3 : size (act (fun i : {i // i ∈ A} => slots χ mark i)
        fun y => -(joint (tilted μ g) Q y - joint (state μ) Q y)) =
          size (act (fun i : {i // i ∈ A} => slots χ mark i)
            fun y => joint (tilted μ g) Q y - joint (state μ) Q y) := by
      simp only [size, act, mul_neg, sum_neg_distrib, neg_sq]
    rw [e1, e3]
    have h4 := shift_size (J := {i // i ∈ A}) hg hQ h ht hθ hε le_rfl (fun i => mark i) (by omega)
      (by omega)
    rw [one_mul, hc] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ hf)
    have h5 : (2 * (#A : ℝ)) ^ (3 * #A) ≤ ((2 * m' : ℝ) ^ 3) ^ #A := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _) _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA'.trans hJ) two_pos.le
    refine h5.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith [pow_pos (by linarith : (0:ℝ) < 2 * m') 3]
  · have e1 : ((kept (fun _ => True) (state μ) Q).add
        (kept (fun n => n ≤ 3) (tilted μ g) Q).neg : Family J V) A = joint (state μ) Q := by
      funext y
      change (if True then joint (state μ) Q y else 0) + -(if #A ≤ 3 then joint (tilted μ g) Q y else 0) = _
      rw [ite_eq_left trivial, ite_eq_right h3]; ring
    rw [e1]
    refine (h.high {i // i ∈ A} (by omega) (by omega) (fun i => mark i) (by omega)).trans ?_
    refine le_mul_of_one_le_left hf (one_le_pow₀ ?_)
    have := one_le_pow₀ (by linarith : (1:ℝ) ≤ 2 * m') (n := 3)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
