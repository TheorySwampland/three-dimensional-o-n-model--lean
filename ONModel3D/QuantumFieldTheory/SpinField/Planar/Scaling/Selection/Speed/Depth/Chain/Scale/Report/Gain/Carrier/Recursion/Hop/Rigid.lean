module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Reduced
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For every large block ratio the recursion of the fixed law contracts,
and its slow solutions are constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop

open Filter Finset Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Selection.Network.Eliminate (low)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ p : ℝ}

theorem stepRate_small (hp : 3 < p) :
    Tendsto (fun m : ℕ => stepRate m p ((m:ℝ)^(-p))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m : ℕ => (width m:ℝ)^3*(m:ℝ)^(-p)) atTop (𝓝 0) := by
    have h₂ := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop).const_mul (27:ℝ)
    rw [mul_zero] at h₂
    refine squeeze_zero' (.of_forall fun m => by positivity) ?_ h₂
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have h₃ : (width m:ℝ)^3 ≤ (3*(m:ℝ))^3 := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
      exact_mod_cast (show width m ≤ 3*m by unfold width; omega)
    have h₄ : (m:ℝ)^3*(m:ℝ)^(-p) = (m:ℝ)^(-(p-3)) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hm₀]
      congr 1
      push_cast
      ring
    calc
      _ ≤ (3*(m:ℝ))^3*(m:ℝ)^(-p) := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hm₀.le _)
      _ = 27*((m:ℝ)^3*(m:ℝ)^(-p)) := by ring
      _ = _ := by rw [h₄]; rfl
  have h₂ := ((h₁.add (highRate_small hp)).const_mul 18)
  rw [add_zero,mul_zero] at h₂
  refine h₂.congr fun m => ?_
  unfold stepRate highRate
  ring

theorem fixed_rigid (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {ν : Collision.State}
    (a : Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (hΔ : 1/2 < Δ) (hp : 3 < p) (hlow : low Q Δ p = low Q Δ 3) [FiniteDimensional ℝ (low Q Δ p)] :
    ∀ᶠ m : ℕ in atTop, ∃ (hm : 8 ≤ width m), ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ γ₀ > (0:ℝ), ∀ {v : space Q Δ},
      v ∈ fixedEigen s ho 0 → ⟪v,v⟫ = 1 → ∀ {f : low Q Δ p →L[ℝ] space Q Δ}
      {g : space Q Δ →L[ℝ] low Q Δ p}, ‖f‖ ≤ 2 → ‖g‖ ≤ 2 → ‖g.comp f-1‖ ≤ 1/4 →
      (m:ℝ)^p*‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ 1 →
      (∀ l, ‖states s h ho hm v f g l‖ ≤ ‖states s h ho hm v f g 0‖*t^l) ∧
      ∀ γ, 0 ≤ γ → γ ≤ γ₀ → Rigid (fun l => (coefficientMap f g).comp (states s h ho hm v f g l)) γ := by
  filter_upwards [(stepRate_small hp).eventually (gt_mem_nhds zero_lt_one),
    (highRate_small hp).eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 4] with m h₁ h₂ hm₄
  have hm : 8 ≤ width m := by unfold width; omega
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hw₀ : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  let t := stepRate m p ((m:ℝ)^(-p))
  have ht : 0 < t := by
    have h₃ : 0 < (8/(width m:ℝ))^p := Real.rpow_pos_of_pos (by positivity) _
    have h₄ : 0 < (m:ℝ)^(-p) := Real.rpow_pos_of_pos hm₀ _
    change 0 < 2*((width m:ℝ)^3*(((m:ℝ)^(-p)+(8/(width m:ℝ))^p)*9))
    positivity
  obtain ⟨γ₁,hγ₁,hstill⟩ := evenHop_still s h ho a hΔ hp hlow hm h₂
  have h₃ : ∀ᶠ γ in 𝓝 (0:ℝ), t*Real.exp γ < 1 := by
    have : Tendsto (fun γ : ℝ => t*Real.exp γ) (𝓝 0) (𝓝 (t*Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).const_mul _
    rw [Real.exp_zero,mul_one] at this
    exact this.eventually (gt_mem_nhds h₁)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp h₃
  refine ⟨hm,t,⟨ht,h₁⟩,min γ₁ (ε/2),lt_min hγ₁ (half_pos hε),?_⟩
  intro v hv hv₁ f g hf hg hc hd
  have hd' : ‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ (m:ℝ)^(-p) := by
    rw [Real.rpow_neg hm₀.le,inv_eq_one_div,le_div_iff₀ (Real.rpow_pos_of_pos hm₀ _),mul_comm]
    exact hd
  have hstates (l : ℕ) := (states_norm s h ho a hΔ hm (by linarith only [hp]) hv hv₁ hf hg
    (Real.rpow_nonneg hm₀.le _) hd' (hc.trans (by norm_num)) l).2
  refine ⟨hstates,fun γ hγ₀ hγ => ?_⟩
  have hsmall : t*Real.exp γ < 1 := hball (y := γ) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hγ₀]
    linarith only [hγ.trans (min_le_right _ _),hε])
  exact reduce_rigid _ _ _ ht hγ₀ hsmall hstates (hstill γ hγ₀ (hγ.trans (min_le_left _ _))).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
