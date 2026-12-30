module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Wide
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed wall radius costs a constant in the high part of the step.
The contraction and rigidity estimates hold for all large block ratios. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop

open Filter Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Selection.Network.Eliminate (low)
open Stress.Insertion.Radial (flow)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ p : ℝ} {R : Spacing}

theorem wideRate_small (R : Spacing) (hp : 3 < p) :
    Tendsto (fun m : ℕ => wideRate R m p ((m:ℝ)^(-p))) atTop (𝓝 0) := by
  have h := (stepRate_small hp).add ((highRate_small hp).mul_const (18*((R.val^p)⁻¹-1)))
  rw [zero_mul,add_zero] at h
  refine h.congr fun m => ?_
  unfold stepRate highRate wideRate
  rw [div_mul_eq_div_div,Real.div_rpow (by positivity) R.property.le,div_eq_mul_inv _ (R.val^p)]
  ring

theorem wide_rigid (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {ν : Collision.State}
    (a : Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (hΔ : 1/2 < Δ) (hR : R.val ≤ 1) (hp : 3 < p) (hlow : low Q Δ p = low Q Δ 3)
    [FiniteDimensional ℝ (low Q Δ p)] :
    ∀ᶠ m : ℕ in atTop, ∃ (hm : 8 ≤ width m), ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ γ₀ > (0:ℝ), ∀ {v : space Q Δ},
      v ∈ fixedEigen s ho 0 → ⟪v,v⟫ = 1 → ∀ {f f' : low Q Δ p →L[ℝ] space Q Δ}
      {g : space Q Δ →L[ℝ] low Q Δ p},
      (∀ x, flow (magneticExtension (normalizedKernel Q)) Δ R.val (f' x) = f x) →
      ‖f‖ ≤ 2 → ‖g‖ ≤ 2 → ‖g.comp f-1‖ ≤ 1/4 →
      (m:ℝ)^p*‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ 1 →
      (∀ l, ‖states s h ho hm v f' (wideRow R g) l‖ ≤ ‖states s h ho hm v f' (wideRow R g) 0‖*t^l) ∧
      ∀ γ, 0 ≤ γ → γ ≤ γ₀ → t*Real.exp γ < 1 ∧ highRate m p*Real.exp γ < 1 ∧
        Rigid (fun l => (coefficientMap f' (wideRow R g)).comp
          (states s h ho hm v f' (wideRow R g) l)) γ := by
  have hR₀ : 0 < R.val := R.property
  have hw : Tendsto (fun m : ℕ => (width m:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (show m ≤ width m by unfold width; omega)
  filter_upwards [(wideRate_small R hp).eventually (gt_mem_nhds zero_lt_one),
    (highRate_small hp).eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 4,
    hw.eventually_ge_atTop (8/R.val)] with m h₁ h₂ hm₄ h₅
  have hm : 8 ≤ width m := by unfold width; omega
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmR : 8 ≤ (width m:ℝ)*R.val := (div_le_iff₀ hR₀).mp h₅
  have hw₀ : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  let t := wideRate R m p ((m:ℝ)^(-p))
  have ht : 0 < t := by
    unfold t wideRate
    positivity
  obtain ⟨γ₁,hγ₁,hstill⟩ := evenHop_still s h ho a hΔ hp hlow hm h₂
  have h₃ : ∀ᶠ γ in 𝓝 (0:ℝ), t*Real.exp γ < 1 := by
    have := (Real.continuous_exp.tendsto 0).const_mul t
    rw [Real.exp_zero,mul_one] at this
    exact this.eventually (gt_mem_nhds h₁)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp h₃
  refine ⟨hm,t,⟨ht,h₁⟩,min γ₁ (ε/2),lt_min hγ₁ (half_pos hε),?_⟩
  intro v hv hv₁ f f' g hff hf hg hc hd
  have hd' : ‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ (m:ℝ)^(-p) := by
    rw [Real.rpow_neg hm₀.le,inv_eq_one_div,le_div_iff₀ (Real.rpow_pos_of_pos hm₀ _),mul_comm]
    exact hd
  have hstates (l : ℕ) := (wide_states s h ho a hΔ hm (by linarith only [hp]) hv hv₁ hR hmR hff hf hg
    (Real.rpow_nonneg hm₀.le _) hd' (hc.trans (by norm_num)) l).2
  refine ⟨hstates,fun γ hγ₀ hγ => ?_⟩
  have hsmall : t*Real.exp γ < 1 := hball (y := γ) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hγ₀]
    linarith only [hγ.trans (min_le_right _ _),hε])
  obtain ⟨hhigh,hstill'⟩ := hstill γ hγ₀ (hγ.trans (min_le_left _ _))
  exact ⟨hsmall,hhigh,reduce_rigid _ _ _ ht hγ₀ hsmall hstates hstill'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
