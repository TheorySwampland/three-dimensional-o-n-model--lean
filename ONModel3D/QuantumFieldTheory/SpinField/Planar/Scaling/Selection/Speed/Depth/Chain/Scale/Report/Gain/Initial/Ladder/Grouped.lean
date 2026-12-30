module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Reduce
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A report which passes the local estimate on narrow cells passes it on
all sufficiently wide cells, with any prescribed error. The number of
narrow cells per wide cell does not depend on the lattice width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open Filter MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Posterior (likelihood)
open Stress.Fixed.Gap.Report (Test)
open Block (pinsets localGap width)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Change (free weight_test)
open Recovery.Letter.Sensor (LocalWord pad)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

private theorem pinsets_card : ∃ N : ℕ, ∀ v, (pinsets v).card ≤ N := by
  refine ⟨2^(box 3).card,fun v => ?_⟩
  unfold pinsets
  rw [Finset.card_powerset]
  have h : ((move v (box 3)).erase v).card ≤ (box 3).card :=
    (Finset.card_erase_le).trans_eq (Finset.card_map _)
  generalize (box 3).card = k at h ⊢
  exact Nat.pow_le_pow_right two_pos h

private theorem size_small (K a : ℝ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ g₀ : ℕ, 3 ≤ g₀ ∧ ∀ g : ℕ, g₀ ≤ g → K * ((1+((combine 3 g : ℕ):ℝ))^2 *
      Real.exp (-(a*(((combine 3 g : ℕ):ℝ)-g)))) ≤ ε := by
  have h₁ : Tendsto (fun g : ℕ => (a*(g:ℝ))^2 * Real.exp (-(a*(g:ℝ)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have h₂ := h₁.const_mul (|K| * 121/a^2)
  rw [mul_zero] at h₂
  obtain ⟨g₀,hg₀⟩ := (h₂.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max 3 g₀,le_max_left _ _,fun g hg => ?_⟩
  have h3 : 3 ≤ g := (le_max_left _ _).trans hg
  have hs := (hg₀ g ((le_max_right _ _).trans hg)).le
  have hn : ((combine 3 g : ℕ):ℝ) = 7*g+3 := by unfold combine width; push_cast; ring
  have hgr : (3:ℝ) ≤ g := by exact_mod_cast h3
  rw [hn]
  have he : Real.exp (-(a*(7*(g:ℝ)+3-g))) ≤ Real.exp (-(a*(g:ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (show (g:ℝ) ≤ 7*g+3-g by linarith only [hgr]) ha.le
    linarith only [this]
  have hp : (1+(7*(g:ℝ)+3))^2 ≤ 121*(g:ℝ)^2 := by
    have : 1+(7*(g:ℝ)+3) ≤ 11*g := by linarith only [hgr]
    refine (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
  calc
    _ ≤ |K| * ((121*(g:ℝ)^2) * Real.exp (-(a*(g:ℝ)))) :=
      mul_le_mul (le_abs_self K) (mul_le_mul hp he (Real.exp_pos _).le (by positivity))
        (by positivity) (abs_nonneg _)
    _ = |K| * 121/a^2 * ((a*(g:ℝ))^2 * Real.exp (-(a*(g:ℝ)))) := by
      field_simp
    _ ≤ ε := hs

theorem grouped_everywhere {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0:ℝ), ∃ g₀ : ℕ, 3 ≤ g₀ ∧
    ∀ g : ℕ, g₀ ≤ g → ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {c : Site} {l : ℕ} (P : Sensor A c l), Everywhere P δ → Everywhere (grouped P g) ε := by
  obtain ⟨δ,C,a,hδ,_,ha,h⟩ := wide_gap
  obtain ⟨N,hN⟩ := pinsets_card
  obtain ⟨g₀,h3,hs⟩ := size_small ((N:ℝ)*C) a ha hε
  refine ⟨δ,hδ,g₀,h3,?_⟩
  intro g hg A _ _ _ c l P hP n hn v hv
  let μ := (free c (combine g l) v).toMeasure
  let b : Word A g := fun _ => Classical.choice (P.read (exterior 0) 0).nonempty
  let S (w : LocalWord (Word A g) n v) := (grouped P g).restricted (pad b w) v
  have hS (w : LocalWord (Word A g) n v) := (grouped P g).restricted_measurable (pad b w) v
  let r (w : LocalWord (Word A g) n v) (J : Finset Site) (σ : Ω) : ℝ :=
    likelihood (S w) 0 σ * localGap c (combine g l) (S w) (hS w) 0 v J σ
  have hr (w J) : Test (r w J) (1*2) :=
    (weight_test (hS w)).mul (Block.localGap_fixed c (combine g l) (S w) (hS w) 0 v J)
  have hint (w) : Integrable (fun σ => (∑ J ∈ pinsets v, r w J σ)/2) μ :=
    (integrable_finsetSum _ fun J _ => (hr w J).integrable μ).div_const 2
  have hpoint (σ : Ω) : (grouped P g).average n v σ ≤ ∑ w, (∑ J ∈ pinsets v, r w J σ)/2 := by
    rw [Recovery.Letter.Sensor.average_slice _ b]
    refine Finset.sum_le_sum fun w _ => ?_
    unfold r
    rw [← Finset.mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Posterior.likelihood_pos _ _ σ).le
  refine (integral_mono (((grouped P g).average_test n v).integrable μ)
    (integrable_finsetSum _ fun w _ => hint w) hpoint).trans ?_
  rw [integral_finsetSum _ fun w _ => hint w]
  simp only [integral_div,integral_finsetSum _ fun J _ => (hr _ J).integrable μ]
  rw [← Finset.sum_div,Finset.sum_comm]
  let e := C * (1+((combine 3 g : ℕ):ℝ))^2 * Real.exp (-(a*(((combine 3 g : ℕ):ℝ)-g)))
  have hJ (J) (hJ : J ∈ pinsets v) : (∑ w, ∫ σ, r w J σ ∂μ) ≤ 2*e :=
    h P hP (h3.trans hg) (fun i => near_box hn hv) J hJ b
  have he : 0 ≤ e := by
    have hn : (∑ w, ∫ σ, r w ∅ σ ∂μ) ≤ 2*e := hJ ∅ (Finset.empty_mem_powerset _)
    have : 0 ≤ ∑ w, ∫ σ, r w ∅ σ ∂μ := Finset.sum_nonneg fun w _ => integral_nonneg fun σ =>
      mul_nonneg (Posterior.likelihood_pos _ _ σ).le (Block.localGap_nonneg ..)
    linarith only [hn,this]
  have hsum := Finset.sum_le_card_nsmul _ _ _ hJ
  rw [nsmul_eq_mul] at hsum
  have hc : ((pinsets v).card:ℝ) ≤ N := Nat.cast_le.mpr (hN v)
  have hf := mul_le_mul_of_nonneg_right hc he
  have hl := hs g hg
  have hee : (N:ℝ)*C * ((1+((combine 3 g : ℕ):ℝ))^2 *
      Real.exp (-(a*(((combine 3 g : ℕ):ℝ)-g)))) = (N:ℝ)*e := by
    unfold e
    ring
  rw [hee] at hl
  linarith only [hsum,hf,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
