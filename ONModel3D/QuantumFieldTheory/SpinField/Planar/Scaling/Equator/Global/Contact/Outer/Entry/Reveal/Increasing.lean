module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Mean-square transport along an increasing sequence of observations
on a single law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Reveal

open MeasureTheory Filter
open Recovery.Plane (ProjectionTransport)
open NonGaussian.Charge.Truncation (clip continuous_clip abs_clip clip_eq abs_clip_le)
open scoped Topology

variable {Ω : Type*} {D : ℕ → MeasurableSpace Ω} {J : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private theorem clip_error {X : Ω → ℝ} (hX : MemLp X 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (∫ x, (X x - clip k (X x)) ^ 2 ∂ν) < ε := by
  let W (k : ℕ) (x : Ω) := (X x - clip k (X x)) ^ 2
  have ht : Tendsto (fun k => ∫ x, W k x ∂ν) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * (X x ^ 2 + X x ^ 2)) ?_
      ((hX.integrable_sq.add hX.integrable_sq).const_mul 2) (fun k => .of_forall fun x => ?_) ?_
    · intro k
      exact (continuous_id.pow 2).comp_aestronglyMeasurable (hX.aestronglyMeasurable.sub
        ((continuous_clip k).comp_aestronglyMeasurable hX.aestronglyMeasurable))
    · change ‖(X x - clip k (X x))^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := sq_le_sq.mpr (abs_clip_le (Nat.cast_nonneg k) (X x))
      nlinarith only [h,sq_nonneg (X x + clip k (X x))]
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |X x|] with k hk
      simp [W,clip_eq hk]
  rw [integral_zero] at ht
  exact (ht.eventually_lt_const hε).exists

private theorem bounded_limit (F : Filtration ℕ m) {Y : Ω → ℝ} (hY : MemLp Y 2 ν)
    {c : ℝ} (hc : ∀ᵐ x ∂ν, |Y x| ≤ c) :
    Tendsto (fun n => ∫ x, ((ν[Y | F n]) x - (ν[Y | ⨆ j, F j]) x)^2 ∂ν) atTop (𝓝 0) := by
  have hC (L : MeasurableSpace Ω) : ∀ᵐ x ∂ν, |(ν[Y | L]) x| ≤ c :=
    ae_bdd_abs_condExp_of_ae_bdd_abs hc
  have hInt (n : ℕ) : Integrable (fun x => ((ν[Y | F n]) x - (ν[Y | ⨆ j, F j]) x)^2) ν :=
    ((hY.condExp one_le_two).sub (hY.condExp one_le_two)).integrable_sq
  have ht : Tendsto (fun n => ∫ x, ((ν[Y | F n]) x - (ν[Y | ⨆ j, F j]) x)^2 ∂ν)
      atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (c+c)^2)
      (fun n => (hInt n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hC (F n),hC (⨆ j, F j)] with x hx hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (abs_sub ((ν[Y | F n]) x) ((ν[Y | ⨆ j, F j]) x)).trans (add_le_add hx hy)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    · filter_upwards [tendsto_ae_condExp (μ := ν) (ℱ := F) Y] with x hx
      simpa only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hx.sub (tendsto_const_nhds (x := (ν[Y | ⨆ j, F j]) x))).pow 2
  simpa only [integral_zero] using ht

private theorem fixed_limit (F : Filtration ℕ m) {X : Ω → ℝ} (hX : MemLp X 2 ν) :
    Tendsto (fun n => ∫ x, ((ν[X | F n]) x - (ν[X | ⨆ j, F j]) x)^2 ∂ν) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ =>
    h.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := clip_error hX (show 0 < ε / 12 by positivity)
  let Y (x : Ω) := clip k (X x)
  have hb : ∀ᵐ x ∂ν, |Y x| ≤ (k : ℝ) := .of_forall fun x => abs_clip (Nat.cast_nonneg k) (X x)
  have hY : MemLp Y 2 ν := MemLp.of_bound
    ((continuous_clip k).comp_aestronglyMeasurable hX.aestronglyMeasurable) k
    (by simpa only [Real.norm_eq_abs] using hb)
  filter_upwards [(bounded_limit F hY hb).eventually_lt_const (show 0 < ε/6 by positivity)] with n hn
  let L := ⨆ j, F j
  let _ : MeasurableSpace Ω := m
  have h₁ := Recovery.Strong.Extension.contraction (mΩ := m) (μ := ν) (F n) hX hY
  have h₂ := Recovery.Strong.Extension.contraction (mΩ := m) (μ := ν) L hY hX
  simp_rw [sub_sq_comm (Y _)] at h₂
  have h := Recovery.Strong.Coupling.chain (ρ := ν) (hX.condExp (m := F n) one_le_two)
    (hY.condExp (m := F n) one_le_two) (hY.condExp (m := L) one_le_two)
    (hX.condExp (m := L) one_le_two)
  change (∫ x, (X x - Y x)^2 ∂ν) < ε / 12 at hk
  exact h.trans_lt (by linarith only [h₁,h₂,hn,hk])

/-- Increasing observations transport the conditioned readings on the
same probability law, including readings that vary at each stage. -/
theorem increasing (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hl : ∀ n, D n ≤ m) (hm : Monotone D) (he : (⨆ n, D n) = J) :
    ProjectionTransport ν ν ν (fun _ => id) id D J := by
  refine ⟨hl,he ▸ iSup_le hl,?_⟩
  intro X Z hX hZ h
  refine ⟨hX.condExp one_le_two,fun n => (hZ n).condExp one_le_two,?_⟩
  let F : Filtration ℕ m := ⟨D,hm,hl⟩
  have hXlim := fixed_limit F hX
  change Tendsto (fun n => ∫ x, ((ν[X | D n]) x - (ν[X | ⨆ j, D j]) x)^2 ∂ν) atTop (𝓝 0) at hXlim
  rw [he] at hXlim
  have hlim := ((h.limit.add hXlim).const_mul (3 : ℝ))
  simp only [add_zero,mul_zero,Function.comp_apply,id_eq] at hlim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hlim
  have h₁ := Recovery.Strong.Extension.contraction (D n) (hZ n) hX
  have hh := Recovery.Strong.Coupling.chain ((hZ n).condExp (m := D n) one_le_two)
    (hX.condExp (m := D n) one_le_two) (hX.condExp (m := J) one_le_two)
    (hX.condExp (m := J) one_le_two)
  simp only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero,add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Reveal
end
