module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Factor
import Mathlib.Tactic.Positivity

/-! For the compensated sheet the contour bound concerns the whole restored radius. The normalized leading vector stays in the original unit. -/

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
open Slot (Mass Line extract)
open Report (Replacement)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)

variable {κ : Type} {F : Network.Flow.Frame κ} {q γ Δ σ : ℝ}
    [Fintype ι] [DecidableEq ι] {D : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι D M →ₐ[ℝ] RealJet n)
    (B : Replacement F q Δ σ) (y : (ι → ℝ) → Table.Map F.Tone)
local notation "W" => Mass F q

def amplified (v : Values n (Fin 2 → W)) (c : Fin 2) (j : ℕ) :=
  shift (specialize ψ (formal (B.factor ∘ y))^j)
    (apply (expand hn ψ (Full.compress B c j ∘ y)) v)

def amplitude (v : Values n (Fin 2 → W)) :=
  pair (expand hn ψ (B.first ∘ y)) v

variable {y}

theorem amplified_limit (hz : ∀ i, constantCoeff (D i) = 0)
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = B.base)
    {K : Table.Map F.Tone → Line (Mass F q) →L[ℝ] Line (Mass F q)}
    (hg : F.ratio.val^Δ < γ) (hk : AnalyticAt ℝ K B.base)
    (hb : ∀ j z, B.residual j z = extract γ j (K z))
    (v : Values n (Fin 2 → W)) (c : Fin 2) :
    Tendsto (amplified hn ψ B y v c) atTop
      (𝓝 (shift (amplitude hn ψ B y v) (expand hn ψ (B.leg c ∘ y)))) := by
  let a := B.first ∘ y
  let x := B.leg c ∘ y
  let b := B.factor ∘ y
  have hb₀ : b 0 = F.ratio.val^Δ := (congrArg B.factor hy₀).trans B.initial
  have ht := Real.rpow_pos_of_pos F.ratio.property Δ
  have he : Jet.constant ℂ n (specialize ψ (formal b)) = ((F.ratio.val^Δ : ℝ) : ℂ) := by
    change Jet.constant ℂ n (ψ (QuotientRing.read D M (formal b))).val = _
    rw [Letter.Period.constant_project hz,residue_read,Germ.constant,hb₀]
  have ha : AnalyticAt ℝ a 0 := B.analytic_first.comp_of_eq hy hy₀
  have hx : AnalyticAt ℝ x 0 := (B.analytic_leg c).comp_of_eq hy hy₀
  have hf : AnalyticAt ℝ b 0 := B.analytic_factor.comp_of_eq hy hy₀
  have h₀ : b 0 ≠ 0 := hb₀.symm ▸ ht.ne'
  let Y := shift (amplitude hn ψ B y v) (expand hn ψ x)
  let P := (ContinuousLinearMap.proj c : (Fin 2 → W) →L[ℝ] W)
  have hu := (residual_zero hn ψ he ht hg (hk.comp_of_eq hy hy₀) P v).const_add Y
  rw [add_zero] at hu
  refine hu.congr fun j => ?_
  let L := fun z => (b z)⁻¹ ^ j • (a z).smulRight (x z)
  let R := fun z => (B.residual j (y z)).comp P
  have hL : AnalyticAt ℝ L 0 := ((hf.inv h₀).pow j).smul
    (((StrongDual.smulRightL ℝ (Fin 2 → W) W).analyticAt_bilinear _).comp (ha.prod hx))
  have hR : AnalyticAt ℝ R 0 :=
    Slot.analytic_comp ((B.analytic_residual j).comp_of_eq hy hy₀) analyticAt_const
  have hC : Full.compress B c j ∘ y = fun z => L z + R z :=
    funext fun _ => ContinuousLinearMap.ext fun _ => rfl
  have hr : (fun z => (extract γ j ((K ∘ y) z)).comp P) = R :=
    funext fun z => congrArg (fun f : W →L[ℝ] W => f.comp P) (hb j (y z)).symm
  rw [hr,amplified,hC,expand_add hn ψ hL hR,action_add,map_add]
  refine congrArg (· + _) ?_
  rw [shift_left]
  unfold L
  rw [cancel_weight hn ψ hf h₀ _ j,rank_action hn ψ ha hx]
  · rfl
  exact ((StrongDual.smulRightL ℝ (Fin 2 → W) W).analyticAt_bilinear _).comp (ha.prod hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
