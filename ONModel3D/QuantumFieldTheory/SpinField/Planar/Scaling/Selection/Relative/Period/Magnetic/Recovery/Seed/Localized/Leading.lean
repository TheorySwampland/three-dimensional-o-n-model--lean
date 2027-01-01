module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Replacement
import Mathlib.Tactic.Positivity

/-! Radial replacement of any magnetic pair converges in the graph norm after restoration of its physical power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset Filter
open Magnetic.Germ (formal specialize)
open Power (shift evaluate_shift)
open scoped Topology Classical

variable {n M : ℕ} {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Network Network.Flow
open Network.Flow.Slot (SpectralWindow Room Mass factor inverse_at)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Network.Flow.Frame κ} {q γ Δ : ℝ} {η : Wide} {o : F.Tables}
    [Fintype ι] [DecidableEq ι] {D : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι D M →ₐ[ℝ] RealJet n)
    (h : Room F q η γ) (p : Slot.Placement F q)
    {y : (ι → ℝ) → Table.Map F.Tone}

local notation "W" => Mass F q

def leading (o : F.Tables) (y : (ι → ℝ) → Table.Map F.Tone)
    (k : ℕ) (c : Fin 2) (v : Values n (Fin 2 → W)) :=
  shift (pair (expand hn ψ (h.first p o k ∘ y)) v)
    (expand hn ψ (h.phi p o c ∘ y))

theorem replace_limit (hz : ∀ i, constantCoeff (D i) = 0)
    (s : SpectralWindow o η Δ γ) (hy : AnalyticAt ℝ y 0)
    (hy₀ : y 0 = F.slice o η.width)
    (k : ℕ) (c : Fin 2) (v : Values n (Fin 2 → W)) :
    Tendsto (fun j : ℕ => shift (specialize ψ (formal (factor o η ∘ y))^j)
      (apply (expand hn ψ (h.replacement p o k j c ∘ y)) v))
      atTop (𝓝 (leading hn ψ h p o y k c v)) := by
  let b := factor o η ∘ y
  let a := h.first p o k ∘ y
  let x := h.phi p o c ∘ y
  have hb : AnalyticAt ℝ b 0 := s.gauge.analytic.comp_of_eq hy hy₀
  have h₀ : b 0 = F.ratio.val^Δ := by
    rw [show b 0 = factor o η (y 0) from rfl,hy₀,s.gauge.initial]
  have ht := Real.rpow_pos_of_pos F.ratio.property Δ
  have hb₀ : b 0 ≠ 0 := h₀.symm ▸ ht.ne'
  have hbase : Jet.constant ℂ n (specialize ψ (formal b)) = ((F.ratio.val^Δ : ℝ) : ℂ) := by
    change Jet.constant ℂ n (ψ (QuotientRing.read D M (formal b))).val = _
    rw [Letter.Period.constant_project hz,residue_read,Germ.constant,h₀]
  have ha : AnalyticAt ℝ a 0 := (h.first_analytic p o s.gauge s.unit k).comp_of_eq hy hy₀
  have hx : AnalyticAt ℝ x 0 := (h.phi_analytic p o s.gauge c).comp_of_eq hy hy₀
  have hr : AnalyticAt ℝ (fun z => (a z).smulRight (x z)) 0 :=
    ((StrongDual.smulRightL ℝ (Fin 2 → W) W).analyticAt_bilinear _).comp (ha.prod hx)
  have hK := (h.kernel_analytic p o (inverse_at η s.unit)).comp_of_eq hy hy₀
  have he := (residual_zero hn ψ hbase ht s.gap hK
    (ContinuousLinearMap.proj c : (Fin 2 → W) →L[ℝ] W) v).const_add (leading hn ψ h p o y k c v)
  rw [add_zero] at he
  refine he.congr fun j => ?_
  let L := fun z => (b z)⁻¹ ^ j • (a z).smulRight (x z)
  let R := fun z => (h.residual p o j (y z)).comp
    (ContinuousLinearMap.proj c : (Fin 2 → W) →L[ℝ] W)
  have hL : AnalyticAt ℝ L 0 := ((hb.inv hb₀).pow j).smul hr
  have hR : AnalyticAt ℝ R 0 :=
    Slot.analytic_comp ((h.residual_analytic p o s.unit j).comp_of_eq hy hy₀) analyticAt_const
  change leading hn ψ h p o y k c v +
    shift (specialize ψ (formal b)^j) (apply (expand hn ψ R) v) =
    shift (specialize ψ (formal b)^j) (apply (expand hn ψ (fun z => L z + R z)) v)
  rw [expand_add hn ψ hL hR,action_add,map_add,shift_left]
  conv_rhs => lhs; rw [shift_left]
  unfold L
  rw [cancel_weight hn ψ hb hb₀ hr,rank_action hn ψ ha hx,leading]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
