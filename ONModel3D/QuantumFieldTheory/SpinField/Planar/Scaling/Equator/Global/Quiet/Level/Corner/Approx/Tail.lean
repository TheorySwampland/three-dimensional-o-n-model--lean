module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A geometric series of increments with decay ratio 1/16 dominates
the factor six in the entropy bound for sums. All finite tails have a
uniform bound, which also controls the difference from the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D : ℝ}
    {Y V : H →L[ℂ] H}

private theorem tail_bound (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    {Y : ℕ → H →L[ℂ] H} (hY : ∀ n, Y n ∈ M.commutant)
    (hD : 0 < D) (he : ∀ n, budget M ((Y (n+1) - Y n) Ω) Ω ≤ D * (1/16)^n)
    (n m : ℕ) :
    budget M ((Y (n+m) - Y n) Ω) Ω ≤ 12*D*(1/16)^n := by
  induction m generalizing n with
  | zero =>
    simp only [sub_self,zero_apply,budget,reading_zero,norm_zero,
      zero_pow two_ne_zero,add_zero]
    positivity
  | succ m ih =>
    have hi : Y (n + m.succ) - Y n =
        (Y (n+1+m) - Y (n+1)) + (Y (n+1) - Y n) := by
      rw [sub_add_sub_cancel,show n + m.succ = n+1+m by omega]
    rw [hi,add_apply]
    refine (sum_bound hm hΩ (sub_mem (hY _) (hY _)) (sub_mem (hY _) (hY _))).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (ih (n+1)) (he n)) (by positivity)).trans ?_)
    rw [pow_succ]
    linarith only [show 0 ≤ D*(1/16)^n by positivity]

/-- All the approximating vectors can be chosen with a common entropy
budget. Their residuals have arbitrarily small budgets in the limit. -/
def Ready (M : VonNeumannAlgebra H) (x Ω : H) : Prop :=
  Admissible M x Ω ∧ ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ →
    ∃ Y ∈ M.commutant, budget M (Y Ω) Ω ≤ B ∧ Controlled M (x-Y Ω) Ω δ

theorem Rate.ready (h : Rate M x Ω) (hm : Approximable M) (hΩ : ‖Ω‖ = 1) : Ready M x Ω := by
  obtain ⟨D,hD,Y,hY,ht,he⟩ := h.sequence hΩ
  have hh := tail_bound hm hΩ hY hD he
  let B := 6*(12*D + budget M (Y 0 Ω) Ω)
  have hB : 0 < B := by
    have hn : 0 ≤ budget M (Y 0 Ω) Ω := add_nonneg (reading_nonneg _ _ hΩ) (sq_nonneg _)
    unfold B
    positivity
  have hb (n : ℕ) : budget M (Y n Ω) Ω ≤ B := by
    have hn := hh 0 n
    rw [zero_add,pow_zero,mul_one] at hn
    have hs := sum_bound hm hΩ (sub_mem (hY n) (hY 0)) (hY 0)
    rw [← add_apply,sub_add_cancel] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) (by positivity))
  have hc : Controlled M x Ω B := ⟨Y,hY,ht,hb⟩
  refine ⟨(hc.limit hΩ).1,B,hB,fun δ hδ => ?_⟩
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).const_mul (12*D)
  rw [mul_zero] at hu
  obtain ⟨n,hn⟩ := (hu.eventually_lt_const hδ).exists
  refine ⟨Y n,hY n,hb n,fun m => Y (n+m) - Y n,fun m => sub_mem (hY _) (hY n),
    ?_,fun m => (hh n m).trans hn.le⟩
  exact (ht.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)).sub_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx
