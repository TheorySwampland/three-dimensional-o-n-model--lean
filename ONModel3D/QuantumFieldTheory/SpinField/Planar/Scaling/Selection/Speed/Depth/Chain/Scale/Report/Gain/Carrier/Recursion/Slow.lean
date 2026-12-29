module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Limit
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A detector of the constant solutions controls the whole moving
sequence. The proof normalizes a counterexample at its discounted
maximum, so no a priori bound on the ratio is needed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Finset Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem maximum (K : ℕ) (a : ℤ → E) (γ : ℝ) :
    ∃ (A : ℝ) (n : ℤ), 0 ≤ A ∧ n.natAbs ≤ K ∧ ‖a n‖ = A*exp (γ*n.natAbs) ∧
      ∀ j : ℤ, j.natAbs ≤ K → ‖a j‖ ≤ A*exp (γ*j.natAbs) := by
  have hne : (Icc (-(K:ℤ)) K).Nonempty := ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨n,hn,hmax⟩ := exists_max_image _ (fun j : ℤ => ‖a j‖*exp (-(γ*j.natAbs))) hne
  have hback (j : ℤ) : ‖a j‖ = ‖a j‖*exp (-(γ*j.natAbs))*exp (γ*j.natAbs) := by
    rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  refine ⟨‖a n‖*exp (-(γ*n.natAbs)),n,by positivity,?_,hback n,fun j hj => ?_⟩
  · have := mem_Icc.mp hn
    omega
  · rw [hback j]
    exact mul_le_mul_of_nonneg_right (hmax j (mem_Icc.mpr (by omega))) (Real.exp_nonneg _)

variable [FiniteDimensional ℝ E]

/-- A nonnegative reading which does not vanish on any normalized
limit of the sequence. -/
@[expose] def Detects {σ : Type*} (F : Filter σ) (K : σ → ℕ) (M₀ : ℕ → E →L[ℝ] E) (γ : ℝ)
    (a : σ → ℤ → E) (ρ x : σ → ℝ) : Prop :=
  ∀ U : Ultrafilter σ, (U:Filter σ) ≤ F → ∀ (A : σ → ℝ) (v : E), v ≠ 0 → v = ∑' l : ℕ, M₀ l v →
    (∀ᶠ s in (U:Filter σ), 0 < A s ∧
      ∀ j : ℤ, j.natAbs ≤ K s → ‖a s j‖ ≤ A s*exp (γ*j.natAbs)) →
    Tendsto (fun s => ρ s/A s) (U:Filter σ) (𝓝 0) →
    (∀ j : ℤ, Tendsto (fun s => (A s)⁻¹ • a s j) (U:Filter σ) (𝓝 v)) →
    ¬Tendsto (fun s => x s/A s) (U:Filter σ) (𝓝 0)

theorem bound {σ : Type*} {F : Filter σ} {K : σ → ℕ} {M : σ → ℤ → ℕ → E →L[ℝ] E}
    {M₀ : ℕ → E →L[ℝ] E} {c C γ : ℝ} (h : Moving F K M M₀ c C) (hγ : 0 < γ)
    (hc : γ < c) (hr : Rigid M₀ γ) {a : σ → ℤ → E} {ρ x : σ → ℝ}
    (hρ : ∀ᶠ s in F, 0 < ρ s) (hx : ∀ᶠ s in F, 0 ≤ x s)
    (he : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖residual K M a s j‖ ≤ ρ s*exp (γ*j.natAbs))
    (hout : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → K s < 2*j.natAbs →
      ‖a s j‖ ≤ ρ s*exp (γ*j.natAbs))
    (hd : Detects F K M₀ γ a ρ x) :
    ∃ B > (0:ℝ), ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖a s j‖ ≤ B*(x s+ρ s)*exp (γ*j.natAbs) := by
  choose A n hA₀ hn hA ha using fun s => maximum (K s) (a s) γ
  by_contra hneg
  push Not at hneg
  let G := F ⊓ principal {s | 0 < A s}
  have hfreq (B : ℝ) (hB : 0 < B) : ∃ᶠ s in G, B*(x s+ρ s) < A s := by
    refine frequently_inf_principal.mpr ?_
    refine ((hneg B hB).and_eventually (hρ.and hx)).mono fun s hs => ?_
    obtain ⟨⟨j,hj,hlt⟩,h₁,h₂⟩ := hs
    have hlt' : B*(x s+ρ s) < A s := lt_of_mul_lt_mul_right (hlt.trans_le (ha s j hj))
      (Real.exp_nonneg _)
    exact ⟨(by positivity : 0 ≤ B*(x s+ρ s)).trans_lt hlt',hlt'⟩
  have hcluster : MapClusterPt 0 G fun s => (x s+ρ s)/A s := by
    refine mapClusterPt_iff_frequently.mpr fun S hS => ?_
    obtain ⟨ε,hε,hS⟩ := Metric.mem_nhds_iff.mp hS
    refine ((hfreq ε⁻¹ (inv_pos.mpr hε)).and_eventually
      ((hρ.and hx).filter_mono inf_le_left)).mono fun s hs => hS ?_
    obtain ⟨hlt,h₁,h₂⟩ := hs
    have hp : 0 ≤ x s+ρ s := by positivity
    have hA' : 0 < A s := (mul_nonneg (inv_nonneg.mpr hε.le) hp).trans_lt hlt
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hp hA'.le),
      div_lt_iff₀ hA']
    exact (inv_mul_lt_iff₀ hε).mp hlt
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hUF : (U:Filter σ) ≤ F := hU.trans inf_le_left
  have hpos : ∀ᶠ s in (U:Filter σ), 0 < A s :=
    hU.trans inf_le_right (mem_principal_self _)
  have hρ' := hρ.filter_mono hUF
  have hx' := hx.filter_mono hUF
  have hsmall : Tendsto (fun s => ρ s/A s) (U:Filter σ) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [hρ',hpos] with s h₁ h₂ using div_nonneg h₁.le h₂.le
    · filter_upwards [hx',hpos] with s h₁ h₂
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left h₁) h₂.le
  have hread : Tendsto (fun s => x s/A s) (U:Filter σ) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [hx',hpos] with s h₁ h₂ using div_nonneg h₁ h₂.le
    · filter_upwards [hρ',hpos] with s h₁ h₂
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right h₁.le) h₂.le
  have hcenter : ∀ᶠ s in (U:Filter σ), 2*(n s).natAbs ≤ K s ∧
      ‖a s (n s)‖ = A s*exp (γ*(n s).natAbs) := by
    filter_upwards [hout.filter_mono hUF,hpos,hsmall.eventually_lt_const one_pos] with s h₁ h₂ h₃
    refine ⟨?_,hA s⟩
    by_contra hh
    have h₄ := h₁ (n s) (hn s) (by omega)
    rw [hA s] at h₄
    exact absurd (le_of_mul_le_mul_right h₄ (Real.exp_pos _)) (not_le.mpr ((div_lt_one h₂).mp h₃))
  have hsize : ∀ᶠ s in (U:Filter σ), ∀ j : ℤ, j.natAbs ≤ K s →
      ‖a s j‖ ≤ A s*exp (γ*j.natAbs) := .of_forall ha
  obtain ⟨v,hv,hfix,hlim⟩ := normalized (h.mono hUF) hγ hc hr hpos hsize hcenter
    (he.filter_mono hUF) hsmall
  exact hd U hUF A v hv hfix (hpos.and hsize) hsmall hlim hread

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
