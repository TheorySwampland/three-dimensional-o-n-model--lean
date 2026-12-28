module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Panel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrary precision on moving fine and coarse windows. The
order is fixed before visiting the sample and both remainders use
the same clipped-law comparison moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open Reference Reading Clipping Green Trajectory Finset Asymptotics Filter

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ}

theorem slow_of_poly (ha : PositiveScale l a) {g : ι → ℝ}
    {D : ℕ} (h : g =O[l] fun s => window a s ^ D) : Slow l a g := by
  intro δ hδ
  have he := ((isLittleO_pow_exp_pos_mul_atTop D hδ).comp_tendsto ha.window_top).isBigO
  refine h.trans (he.congr_right fun s => ?_)
  rw [Function.comp_apply,rate,neg_neg]

theorem arbitrary (ha : PositiveScale l a) {g v d : ι → ℝ} {k N : ℕ} {C : ℝ}
    (hk : 2*N ≤ k) (hd : Input l a d) (hv : Slow l a v)
    (he : ∀ᶠ s in l, 0 ≤ g s ∧ g s ≤ C * (v s * d s)^k) :
    g =O[l] fun s => a s ^ N := by
  have hh : g =O[l] (fun s => C * (v s * d s)^k) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [he] with s hs
    rw [Real.norm_of_nonneg hs.1]
    exact hs.2
  have hu := ((hv (1/4) (by norm_num)).mul (hd (1/4) (by norm_num))).congr_right
    (rate_mul a (-(1/4)) (1-1/4))
  refine hh.trans (((hu.pow k).const_mul_left C).trans ?_)
  refine ((isBigO_refl _ l).congr_right (rate_pow a (-(1/4)+(1-1/4)) k)).trans ?_
  refine (rate_mono ha (b := (N:ℝ)) ?_).trans (ha.exponent N (Eventually.of_forall fun _ => le_rfl))
  have hr : 2*(N:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hr]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : ι → ℤ → Letters A} {b : ℕ} {K : Channel b A} {κ : ℝ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Reading.Tests A E} {D : Reading.Tests A F}
    {J : Exhaustion} {w : ℕ → ℕ → ℝ} {S : ι → Finset Site} {r : ι → ℕ}

/-- The coarse support, target test and fine table may all vary
with the visit. For a fixed exponent d the logarithm and conditional
prediction simultaneously have arbitrary power precision. -/
theorem moving (P : ∀ s i, Sample B (p s i)) (Q : ∀ s i, Sample D (q s i))
    (ha : PositiveScale l a) (hr : Reports l a (reports J Q p) w)
    (hκ : 0 < κ) (i : Position l a)
    (hp : ∀ᶠ s in l, Lower (p s (i.val s)) κ ∧ Lower (q s (i.val s)) κ)
    (h : ∀ s, K.support (S s) ⊆ J.box (r s+1))
    (hw : ∀ k : ℕ, 2 ≤ k → Slow l a (fun s => loss κ (J.box (r s+1)) * w k (r s)))
    {X : ∀ s, (↥(S s) → A) → (↥(J.box (r s+1)) → A) → ℝ}
    (hX : ∀ᶠ s in l, ∀ y x, |X s y x| ≤ 1) {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ∀ᶠ n in atTop, (fun s =>
      remainder (P s (i.val s)) (Q s (i.val s)) (h s) n d (X s)) =O[l] fun s => a s ^ N := by
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  let k := (n+2)*d
  have hk : n+2 ≤ k := Nat.le_mul_of_pos_right _ hd
  have hk' : 2 ≤ k := by omega
  obtain ⟨u,hu,hb⟩ := hr.position ha i hk'
  refine arbitrary (C := costBoth n d * 2) (k := k) ha (by omega) hu (hw k hk') ?_
  filter_upwards [hp,hb,hX] with s hs ht hx
  refine ⟨nonneg _ _ _ _ _ _,(bound _ _ _ hκ hs.1 hs.2 n hd hx).trans ?_⟩
  have hm : (record (p s (i.val s)) (q s (i.val s)) (J.box (r s+1))).moment k ≤
      (w k (r s) * u s)^k := ht.2 (r s)
  have hz := loss_nonneg κ (J.box (r s+1))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num) (pow_nonneg hz _))) (cost_nonneg n d)).trans_eq ?_
  rw [mul_assoc (loss _ _),mul_pow (loss _ _)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
