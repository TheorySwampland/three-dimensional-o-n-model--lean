module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalized solutions of a causal recursion with moving kernels.
When only constants grow slower than the discount, the place of the
discounted maximum stays bounded and the limit is a nonzero constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Finset Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slowly growing entire solutions of the fixed recursion are constant. -/
def Rigid (M : ℕ → E →L[ℝ] E) (γ : ℝ) : Prop :=
  ∀ v : ℤ → E, (∀ n, ‖v n‖ ≤ exp (γ*n.natAbs)) → (∀ n, v n = ∑' l : ℕ, M l (v (n-1-l))) →
    ∀ n, v n = v 0

/-- A causal recursion on a growing window, with kernels converging
uniformly at every fixed delay. -/
structure Moving {σ G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Filter σ) (K : σ → ℕ)
    (M : σ → ℤ → ℕ → E →L[ℝ] G) (M₀ : ℕ → E →L[ℝ] G) (c C : ℝ) : Prop where
  growing : Tendsto K F atTop
  limit : ∀ l : ℕ, ∀ ε > (0:ℝ), ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → ‖M s j l-M₀ l‖ ≤ ε
  bound : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → ∀ l : ℕ, ‖M s j l‖ ≤ C*exp (-(c*l))

def residual {σ : Type*} (K : σ → ℕ) (M : σ → ℤ → ℕ → E →L[ℝ] E) (a : σ → ℤ → E)
    (s : σ) (j : ℤ) : E :=
  a s j-∑ l ∈ range (j+K s).toNat, M s j l (a s (j-1-l))

theorem Moving.mono {σ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F G : Filter σ}
    {K : σ → ℕ} {M : σ → ℤ → ℕ → E →L[ℝ] X} {M₀ : ℕ → E →L[ℝ] X} {c C : ℝ}
    (h : Moving F K M M₀ c C) (hG : G ≤ F) :
    Moving G K M M₀ c C :=
  ⟨h.growing.mono_left hG,fun l ε hε => (h.limit l ε hε).filter_mono hG,h.bound.filter_mono hG⟩

theorem shift_price {γ : ℝ} (hγ : 0 ≤ γ) (n m : ℤ) :
    exp (γ*(n+m).natAbs) ≤ exp (γ*n.natAbs)*exp (γ*m.natAbs) := by
  rw [← Real.exp_add,← mul_add]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hγ)
  exact_mod_cast Int.natAbs_add_le n m

theorem delay_summable {γ c C : ℝ} (hγ : 0 ≤ γ) (hc : γ < c) (m : ℤ) :
    Summable fun l : ℕ => C*exp (-(c*l))*exp (γ*(m-1-l).natAbs) := by
  have hg : Summable fun l : ℕ => exp (-(c-γ))^l :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith only [hc]))
  refine Summable.of_norm_bounded (hg.mul_left (|C| * exp (γ*(m.natAbs+1)))) fun l => ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs C,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  rw [← Real.exp_add,← Real.exp_natCast_mul,← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hn : ((m-1-l).natAbs:ℝ) ≤ m.natAbs+1+l := by
    exact_mod_cast (show (m-1-(l:ℤ)).natAbs ≤ m.natAbs+1+l by omega)
  linarith only [mul_le_mul_of_nonneg_left hn hγ]

variable [FiniteDimensional ℝ E]

theorem normalized {σ : Type*} {U : Ultrafilter σ} {K : σ → ℕ} {M : σ → ℤ → ℕ → E →L[ℝ] E}
    {M₀ : ℕ → E →L[ℝ] E} {c C γ : ℝ} (h : Moving (U:Filter σ) K M M₀ c C) (hγ : 0 < γ)
    (hc : γ < c) (hr : Rigid M₀ γ) {a : σ → ℤ → E} {A ρ : σ → ℝ} {n : σ → ℤ}
    (hA : ∀ᶠ s in (U:Filter σ), 0 < A s)
    (ha : ∀ᶠ s in (U:Filter σ), ∀ j : ℤ, j.natAbs ≤ K s → ‖a s j‖ ≤ A s*exp (γ*j.natAbs))
    (hn : ∀ᶠ s in (U:Filter σ), 2*(n s).natAbs ≤ K s ∧ ‖a s (n s)‖ = A s*exp (γ*(n s).natAbs))
    (he : ∀ᶠ s in (U:Filter σ), ∀ j : ℤ, j.natAbs ≤ K s →
      ‖residual K M a s j‖ ≤ ρ s*exp (γ*j.natAbs))
    (hρ : Tendsto (fun s => ρ s/A s) (U:Filter σ) (𝓝 0)) :
    ∃ v : E, v ≠ 0 ∧ v = ∑' l : ℕ, M₀ l v ∧
      ∀ j : ℤ, Tendsto (fun s => (A s)⁻¹ • a s j) (U:Filter σ) (𝓝 v) := by
  let g (s : σ) := A s*exp (γ*(n s).natAbs)
  let b (s : σ) (m : ℤ) := (g s)⁻¹ • a s (n s+m)
  have hroom (R : ℕ) : ∀ᶠ s in (U:Filter σ), 2*R ≤ K s :=
    h.growing.eventually (eventually_ge_atTop (2*R))
  have hinside (m : ℤ) : ∀ᶠ s in (U:Filter σ), (n s+m).natAbs ≤ K s := by
    filter_upwards [hn,hroom m.natAbs] with s h₁ h₂
    have := h₁.1
    omega
  have hg : ∀ᶠ s in (U:Filter σ), 0 < g s := hA.mono fun s hs => mul_pos hs (Real.exp_pos _)
  have hsize : ∀ᶠ s in (U:Filter σ), ∀ m : ℤ, (n s+m).natAbs ≤ K s →
      ‖b s m‖ ≤ exp (γ*(n s+m).natAbs)*(exp (γ*(n s).natAbs))⁻¹ := by
    filter_upwards [ha,hA,hg] with s ha hA hg m hm
    change ‖(g s)⁻¹ • a s (n s+m)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le),inv_mul_le_iff₀ hg]
    refine (ha _ hm).trans_eq ?_
    unfold g
    rw [mul_mul_mul_comm,mul_comm (exp (γ*(n s).natAbs)) (exp _)⁻¹,mul_comm (A s) (exp _),
      mul_assoc (exp _) (A s)]
    field_simp
  have hsize' : ∀ᶠ s in (U:Filter σ), ∀ m : ℤ, (n s+m).natAbs ≤ K s →
      ‖b s m‖ ≤ exp (γ*m.natAbs) := by
    filter_upwards [hsize] with s hs m hm
    refine (hs m hm).trans ?_
    rw [mul_inv_le_iff₀ (Real.exp_pos _),mul_comm (exp _)]
    exact shift_price hγ.le _ _
  have hlim (m : ℤ) : ∃ x, Tendsto (fun s => b s m) (U:Filter σ) (𝓝 x) := by
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) (exp (γ*m.natAbs))).ultrafilter_le_nhds
      (U.map fun s => b s m) (by
        refine le_principal_iff.mpr ?_
        change ∀ᶠ s in (U:Filter σ), b s m ∈ Metric.closedBall (0:E) (exp (γ*m.natAbs))
        filter_upwards [hsize',hinside m] with s h₁ h₂
        exact mem_closedBall_zero_iff.mpr (h₁ m h₂))
    exact ⟨x,hx⟩
  choose v hv using hlim
  have hvb (m : ℤ) : ‖v m‖ ≤ exp (γ*m.natAbs) := by
    refine le_of_tendsto (hv m).norm ?_
    filter_upwards [hsize',hinside m] with s h₁ h₂
    exact h₁ m h₂
  have heq (m : ℤ) : v m = ∑' l : ℕ, M₀ l (v (m-1-l)) := by
    let L (s : σ) := (n s+m+K s).toNat
    let f (s : σ) (l : ℕ) := if l < L s then M s (n s+m) l (b s (m-1-l)) else 0
    have hL (l : ℕ) : ∀ᶠ s in (U:Filter σ), l < L s := by
      filter_upwards [hn,hroom (m.natAbs+l+1)] with s h₁ h₂
      have := h₁.1
      unfold L
      omega
    have ht : Tendsto (fun s => ∑' l, f s l) (U:Filter σ) (𝓝 (∑' l : ℕ, M₀ l (v (m-1-l)))) := by
      refine tendsto_tsum_of_dominated_convergence (delay_summable (C := C) hγ.le hc m) ?_ ?_
      · intro l
        have hk : Tendsto (fun s => M s (n s+m) l) (U:Filter σ) (𝓝 (M₀ l)) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
          filter_upwards [h.limit l (ε/2) (half_pos hε),hinside m] with s h₁ h₂
          rw [dist_zero_right,norm_norm]
          exact (h₁ _ h₂).trans_lt (half_lt_self hε)
        have hp := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto
          (M₀ l,v (m-1-l))).comp (hk.prodMk_nhds (hv (m-1-l)))
        refine hp.congr' ?_
        filter_upwards [hL l] with s hs
        exact (ite_eq_left hs).symm
      · filter_upwards [h.bound,hsize',hinside m] with s h₁ h₂ h₃ l
        unfold f
        split_ifs with hl
        · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h₁ _ h₃ l) (h₂ _ ?_)
            (norm_nonneg _) ((norm_nonneg _).trans (h₁ _ h₃ l)))
          unfold L at hl
          omega
        · rw [norm_zero]
          exact mul_nonneg ((norm_nonneg _).trans (h₁ _ h₃ l)) (Real.exp_nonneg _)
    have hs (s : σ) : ∑' l, f s l = ∑ l ∈ range (L s), M s (n s+m) l (b s (m-1-l)) := by
      rw [tsum_eq_sum (s := range (L s)) fun l hl => ite_eq_right fun h => hl (mem_range.mpr h)]
      exact sum_congr rfl fun l hl => ite_eq_left (mem_range.mp hl)
    have hd : Tendsto (fun s => b s m-∑' l, f s l) (U:Filter σ) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hρ.mul_const (exp (γ*m.natAbs)))
      filter_upwards [he,hinside m,hA,hg] with s he hm hA hg
      have hb : b s m-∑' l, f s l = (g s)⁻¹ • residual K M a s (n s+m) := by
        rw [hs,residual,smul_sub,smul_sum]
        refine congrArg (b s m-·) (sum_congr rfl fun l _ => ?_)
        unfold b
        rw [map_smul]
        congr 3
        ring
      have hρ₀ : 0 ≤ ρ s := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (he _ hm))
        (Real.exp_pos _)
      rw [hb,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le),inv_mul_le_iff₀ hg]
      refine (he _ hm).trans ((mul_le_mul_of_nonneg_left (shift_price hγ.le _ _) hρ₀).trans_eq ?_)
      unfold g
      field_simp
    have h₀ := (hv m).sub hd
    rw [sub_zero] at h₀
    exact tendsto_nhds_unique (h₀.congr fun s => sub_sub_cancel _ _) ht
  have hconst := hr v hvb heq
  have hone : ‖v 0‖ = 1 := by
    refine tendsto_nhds_unique (hv 0).norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hn,hg] with s h₁ h₂
    change 1 = ‖(g s)⁻¹ • a s (n s+0)‖
    rw [add_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h₂.le),h₁.2]
    exact (inv_mul_cancel₀ h₂.ne').symm
  have hside (m : ℤ) (hm : ∀ᶠ s in (U:Filter σ), (n s+m).natAbs < (n s).natAbs) : False := by
    have hle : ‖v m‖ ≤ exp (-γ) := by
      refine le_of_tendsto (hv m).norm ?_
      filter_upwards [hsize,hinside m,hm] with s h₁ h₂ h₃
      refine (h₁ m h₂).trans ?_
      rw [← Real.exp_neg,← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h₄ : ((n s+m).natAbs:ℝ)+1 ≤ (n s).natAbs := by exact_mod_cast h₃
      linarith only [mul_le_mul_of_nonneg_left h₄ hγ.le]
    rw [hconst m,hone] at hle
    exact absurd hle (not_le.mpr (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith only [hγ])))
  have hzero : ∀ᶠ s in (U:Filter σ), n s = 0 := by
    by_contra hh
    have h₁ : ∀ᶠ s in (U:Filter σ), n s ≠ 0 := Ultrafilter.eventually_not.mpr hh
    have h₂ : ∀ᶠ s in (U:Filter σ), 0 < n s ∨ n s < 0 :=
      h₁.mono fun s hs => (lt_or_gt_of_ne hs).symm
    rcases Ultrafilter.eventually_or.mp h₂ with h₃ | h₃
    · exact hside (-1) (h₃.mono fun s hs => by omega)
    · exact hside 1 (h₃.mono fun s hs => by omega)
  refine ⟨v 0,?_,?_,fun j => ?_⟩
  · intro hz
    rw [hz,norm_zero] at hone
    exact zero_ne_one hone
  · refine (heq 0).trans (tsum_congr fun l => ?_)
    rw [hconst]
  · rw [← hconst j]
    refine (hv j).congr' ?_
    filter_upwards [hzero] with s hs
    change (A s*exp (γ*(n s).natAbs))⁻¹ • a s (n s+j) = (A s)⁻¹ • a s j
    rw [hs,zero_add,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
