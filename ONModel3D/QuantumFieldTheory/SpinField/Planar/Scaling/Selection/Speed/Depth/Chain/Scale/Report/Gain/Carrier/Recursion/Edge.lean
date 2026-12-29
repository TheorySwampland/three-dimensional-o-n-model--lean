module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Limit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A causal recursion together with a reading of its potentials controls
the coefficients on the whole window, including both ends. Only
solutions on a half-line with slow growth into the past are tested, so
no bound at the last level is assumed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Finset Real
open scoped Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A past solution with slow growth and vanishing readings ends at zero. -/
@[expose] def Visible (M : ℕ → E →L[ℝ] E) (O : ℕ → E →L[ℝ] G) (γ : ℝ) : Prop :=
  ∀ v : ℤ → E, (∀ n ≤ 0, ‖v n‖ ≤ exp (γ*n.natAbs)) →
    (∀ n ≤ 0, v n = ∑' l : ℕ, M l (v (n-1-l))) → (∀ n ≤ 0, ∑' l : ℕ, O l (v (n-1-l)) = 0) →
    v 0 = 0

variable {σ : Type*}

private theorem kernel_limit [CompleteSpace G] {U : Ultrafilter σ} {K : σ → ℕ} {N : σ → ℤ → ℕ → E →L[ℝ] G}
    {N₀ : ℕ → E →L[ℝ] G} {c C γ : ℝ} (h : Moving (U:Filter σ) K N N₀ c C) (hγ : 0 ≤ γ)
    (hc : γ < c) {n : σ → ℤ} {b : σ → ℤ → E} {v : ℤ → E} (m : ℤ)
    (hm : ∀ᶠ s in (U:Filter σ), (n s+m).natAbs ≤ K s)
    (hb : ∀ᶠ s in (U:Filter σ), ∀ i < m, ‖b s i‖ ≤ exp (γ*i.natAbs))
    (hv : ∀ i < m, Tendsto (fun s => b s i) (U:Filter σ) (𝓝 (v i))) :
    Tendsto (fun s => ∑' l : ℕ, N s (n s+m) l (b s (m-1-l))) (U:Filter σ)
      (𝓝 (∑' l : ℕ, N₀ l (v (m-1-l)))) := by
  refine tendsto_tsum_of_dominated_convergence (delay_summable (C := C) hγ hc m) ?_ ?_
  · intro l
    have hk : Tendsto (fun s => N s (n s+m) l) (U:Filter σ) (𝓝 (N₀ l)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
      filter_upwards [h.limit l (ε/2) (half_pos hε),hm] with s h₁ h₂
      rw [dist_zero_right,norm_norm]
      exact (h₁ _ h₂).trans_lt (half_lt_self hε)
    exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := G)).continuous.tendsto
      (N₀ l,v (m-1-l))).comp (hk.prodMk_nhds (hv (m-1-l) (by omega)))
  · filter_upwards [h.bound,hb,hm] with s h₁ h₂ h₃ l
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h₁ _ h₃ l) (h₂ _ (by omega))
      (norm_nonneg _) ((norm_nonneg _).trans (h₁ _ h₃ l)))

/-- The normalized sequence, with zero before the first level. -/
private def scaled (K : ℕ) (a : ℤ → E) (n : ℤ) (g : ℝ) (m : ℤ) : E :=
  if n+m < -K then 0 else g⁻¹ • a (n+m)

private theorem scaled_sum {K : ℕ} (N : ℕ → E →L[ℝ] G) (a : ℤ → E) (n : ℤ) (g : ℝ) (m : ℤ) :
    ∑' l : ℕ, N l (scaled K a n g (m-1-l)) =
      g⁻¹ • ∑ l ∈ range (n+m+K).toNat, N l (a (n+m-1-l)) := by
  rw [tsum_eq_sum (s := range (n+m+K).toNat) fun l hl => ?_,smul_sum]
  · refine sum_congr rfl fun l hl => ?_
    have := mem_range.mp hl
    rw [scaled,ite_eq_right (by omega),map_smul]
    congr 3
    ring
  · have : ¬l < (n+m+K).toNat := fun h => hl (mem_range.mpr h)
    rw [scaled,ite_eq_left (by omega),map_zero]

omit [NormedSpace ℝ E] in
private theorem maximal (K : ℕ) (a : ℤ → E) (W : ℤ → ℝ) (hW : ∀ j, j.natAbs ≤ K → 0 < W j) :
    ∃ (r : ℝ) (n : ℤ), 0 ≤ r ∧ n.natAbs ≤ K ∧ ‖a n‖ = r*W n ∧
      ∀ j : ℤ, j.natAbs ≤ K → ‖a j‖ ≤ r*W j := by
  have hne : (Icc (-(K:ℤ)) K).Nonempty := ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨n,hn,hmax⟩ := exists_max_image _ (fun j : ℤ => ‖a j‖/W j) hne
  have hn' : n.natAbs ≤ K := by have := mem_Icc.mp hn; omega
  refine ⟨‖a n‖/W n,n,div_nonneg (norm_nonneg _) (hW n hn').le,hn',
    (div_mul_cancel₀ _ (hW n hn').ne').symm,fun j hj => ?_⟩
  exact (div_le_iff₀ (hW j hj)).mp (hmax j (mem_Icc.mpr (by omega)))

variable [FiniteDimensional ℝ E]

theorem Visible.bound [CompleteSpace G] {F : Filter σ} {K : σ → ℕ} {M : σ → ℤ → ℕ → E →L[ℝ] E}
    {O : σ → ℤ → ℕ → E →L[ℝ] G} {M₀ : ℕ → E →L[ℝ] E} {O₀ : ℕ → E →L[ℝ] G} {c C C₁ γ : ℝ}
    (hv : Visible M₀ O₀ γ) (hM : Moving F K M M₀ c C) (hO : Moving F K O O₀ c C) (hγ : 0 ≤ γ)
    (hc : γ < c) {a : σ → ℤ → E} {W : σ → ℤ → ℝ}
    (hW : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → 0 < W s j)
    (hW' : ∀ᶠ s in F, ∀ i j : ℤ, i.natAbs ≤ K s → j.natAbs ≤ K s →
      W s j ≤ exp (γ*(j-i).natAbs)*W s i)
    (he : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → ‖residual K M a s j‖ ≤ C₁*W s j)
    (hr : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖∑ l ∈ range (j+K s).toNat, O s j l (a s (j-1-l))‖ ≤ C₁*W s j) :
    ∃ B > (0:ℝ), ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → ‖a s j‖ ≤ B*W s j := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  by_contra hneg
  push Not at hneg
  let W' (s : σ) (j : ℤ) : ℝ := if 0 < W s j then W s j else 1
  have hpos' (s : σ) (j : ℤ) : 0 < W' s j := by unfold W'; split_ifs with h <;> [exact h; exact one_pos]
  choose r n hr₀ hn hmax ha using fun s => maximal (K s) (a s) (W' s) fun j _ => hpos' s j
  have hsame : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → W' s j = W s j :=
    hW.mono fun s hs j hj => ite_eq_left (hs j hj)
  have hcluster : MapClusterPt 0 F fun s => (1+r s)⁻¹ := by
    refine mapClusterPt_iff_frequently.mpr fun S hS => ?_
    obtain ⟨ε,hε,hS⟩ := Metric.mem_nhds_iff.mp hS
    refine ((hneg ε⁻¹ (inv_pos.mpr hε)).and_eventually (hW.and hsame)).mono fun s hs => hS ?_
    obtain ⟨⟨j,hj,hlt⟩,h₁,h₂⟩ := hs
    have h₃ : ε⁻¹ < r s := by
      have := hlt.trans_le (ha s j hj)
      rw [h₂ j hj] at this
      exact lt_of_mul_lt_mul_right this (h₁ j hj).le
    have hr' := hr₀ s
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    exact inv_lt_of_inv_lt₀ hε (by linarith only [h₃])
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hbig : ∀ᶠ s in (U:Filter σ), 1 ≤ r s := by
    filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with s hs
    by_contra! hlt
    have h₁ : (2:ℝ)⁻¹ ≤ (1+r s)⁻¹ :=
      inv_anti₀ (by linarith only [hr₀ s]) (by linarith only [hlt])
    linarith only [hs,h₁]
  have hsmall : Tendsto (fun s => (r s)⁻¹) (U:Filter σ) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun s => inv_nonneg.mpr (hr₀ s)) ?_
      (by simpa only [mul_zero] using ht.const_mul 2)
    filter_upwards [hbig] with s hs
    have h₀ : 0 < r s := one_pos.trans_le hs
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ h₀]
    linarith only [hs]
  let g (s : σ) := r s*W' s (n s)
  let b (s : σ) := scaled (K s) (a s) (n s) (g s)
  have hg : ∀ᶠ s in (U:Filter σ), 0 < g s := hbig.mono fun s hs =>
    mul_pos (one_pos.trans_le hs) (hpos' s _)
  have hratio : ∀ᶠ s in (U:Filter σ), ∀ m : ℤ, (n s+m).natAbs ≤ K s →
      W' s (n s+m) ≤ exp (γ*m.natAbs)*W' s (n s) := by
    filter_upwards [hW'.filter_mono hU,hsame.filter_mono hU] with s h₁ h₂ m hm
    have := h₁ (n s) (n s+m) (hn s) hm
    rwa [add_sub_cancel_left,← h₂ _ hm,← h₂ _ (hn s)] at this
  have hsize : ∀ᶠ s in (U:Filter σ), ∀ m ≤ 0, ‖b s m‖ ≤ exp (γ*m.natAbs) := by
    filter_upwards [hratio,hg] with s h₁ h₂ m hm
    change ‖scaled _ _ _ _ m‖ ≤ _
    rw [scaled]
    split_ifs with h
    · rw [norm_zero]
      exact (Real.exp_pos _).le
    · have hin : (n s+m).natAbs ≤ K s := by have := hn s; omega
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h₂.le),inv_mul_le_iff₀ h₂]
      refine (ha s _ hin).trans ((mul_le_mul_of_nonneg_left (h₁ m hin) (hr₀ s)).trans_eq ?_)
      unfold g
      ring
  have hlim (m : ℤ) (hm : m ≤ 0) : ∃ x, Tendsto (fun s => b s m) (U:Filter σ) (𝓝 x) := by
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) (exp (γ*m.natAbs))).ultrafilter_le_nhds
      (U.map fun s => b s m) (le_principal_iff.mpr (hsize.mono fun s hs =>
        mem_closedBall_zero_iff.mpr (hs m hm)))
    exact ⟨x,hx⟩
  choose! v hlim using hlim
  have hrest (m : ℤ) : Tendsto (fun s => C₁*exp (γ*m.natAbs)*(r s)⁻¹) (U:Filter σ) (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul (C₁*exp (γ*m.natAbs))
  have hprice {m : ℤ} : ∀ᶠ s in (U:Filter σ), (n s+m).natAbs ≤ K s → ∀ t : ℝ,
      t ≤ C₁*W s (n s+m) → 0 ≤ t → (g s)⁻¹*t ≤ C₁*exp (γ*m.natAbs)*(r s)⁻¹ := by
    filter_upwards [hratio,hg,hsame.filter_mono hU,hbig] with s h₁ h₂ h₃ h₄ hin t h₅ h₆
    have hC₁ : 0 ≤ C₁ := by
      rw [← h₃ _ hin] at h₅
      exact nonneg_of_mul_nonneg_left (h₆.trans h₅) (hpos' s _)
    rw [← h₃ _ hin] at h₅
    rw [inv_mul_le_iff₀ h₂]
    refine h₅.trans ((mul_le_mul_of_nonneg_left (h₁ m hin) hC₁).trans_eq ?_)
    have : r s ≠ 0 := (one_pos.trans_le h₄).ne'
    unfold g
    field_simp
  have hmain (m : ℤ) (hm : m ≤ 0) : v m = ∑' l : ℕ, M₀ l (v (m-1-l)) ∧
      ∑' l : ℕ, O₀ l (v (m-1-l)) = 0 := by
    by_cases hleft : ∀ᶠ s in (U:Filter σ), n s+m < -K s
    · have hz (i : ℤ) (hi : i ≤ m) : v i = 0 := by
        refine tendsto_nhds_unique (hlim i (hi.trans hm)) (tendsto_const_nhds.congr' ?_)
        filter_upwards [hleft] with s hs
        exact (ite_eq_left (by omega)).symm
      have hz' (l : ℕ) : v (m-1-l) = 0 := hz _ (by omega)
      simp only [hz m le_rfl,hz',map_zero,tsum_zero,and_self]
    · have hin : ∀ᶠ s in (U:Filter σ), (n s+m).natAbs ≤ K s := by
        filter_upwards [Ultrafilter.eventually_not.mpr hleft] with s hs
        have := hn s
        omega
      have hb := hsize.mono fun s hs i (hi : i < m) => hs i (hi.le.trans hm)
      have hl (i : ℤ) (hi : i < m) := hlim i (hi.le.trans hm)
      have h₁ := kernel_limit (hM.mono hU) hγ hc m hin hb hl
      have h₂ := kernel_limit (hO.mono hU) hγ hc m hin hb hl
      constructor
      · have hd : Tendsto (fun s => b s m-∑' l : ℕ, M s (n s+m) l (b s (m-1-l)))
            (U:Filter σ) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (hrest m)
          filter_upwards [he.filter_mono hU,hin,hprice (m := m)] with s h₁ h₂ h₃
          have hz : b s m-∑' l : ℕ, M s (n s+m) l (b s (m-1-l)) =
              (g s)⁻¹ • residual K M a s (n s+m) := by
            rw [scaled_sum,residual,smul_sub]
            exact congrArg (· - _) (ite_eq_right (by omega))
          rw [hz,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (hr₀ s) (hpos' s _).le))]
          exact h₃ h₂ _ (h₁ _ h₂) (norm_nonneg _)
        have h₀ := (hlim m hm).sub hd
        rw [sub_zero] at h₀
        exact tendsto_nhds_unique (h₀.congr fun s => sub_sub_cancel _ _) h₁
      · refine tendsto_nhds_unique h₂ (squeeze_zero_norm' ?_ (hrest m))
        filter_upwards [hr.filter_mono hU,hin,hprice (m := m)] with s h₁ h₂ h₃
        rw [scaled_sum,norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (hr₀ s) (hpos' s _).le))]
        exact h₃ h₂ _ (h₁ _ h₂) (norm_nonneg _)
  have hzero := hv v (fun m hm => le_of_tendsto (hlim m hm).norm (hsize.mono fun s hs => hs m hm))
    (fun m hm => (hmain m hm).1) fun m hm => (hmain m hm).2
  have hone : ‖v 0‖ = 1 := by
    refine tendsto_nhds_unique (hlim 0 le_rfl).norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg] with s h₁
    change 1 = ‖scaled _ _ _ _ 0‖
    have := hn s
    rw [scaled,ite_eq_right (by omega),add_zero,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr h₁.le),hmax s]
    exact (inv_mul_cancel₀ h₁.ne').symm
  rw [hzero,norm_zero] at hone
  exact zero_ne_one hone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
