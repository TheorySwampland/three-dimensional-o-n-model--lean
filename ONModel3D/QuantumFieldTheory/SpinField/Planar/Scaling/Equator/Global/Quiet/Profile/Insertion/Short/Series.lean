module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of shortening a physical hole from b to any allowed
inner radius l. The original tilted law, the correction and the
exterior test are fixed throughout the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Real Set Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {ν : State} {B C a r x l b d σ K H M : ℝ}

def Short.fee (P : Pricing ν B) (T : Rate ν) (C K H σ : ℝ) :=
  Short.coefficient P T C K (H*34^σ) * dyadicCost (σ/2)

theorem Short.fee_nonneg (P : Pricing ν B) (T : Rate ν) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : 0 < K) (hH : 0 ≤ H) (hσ : 0 < σ) : 0 ≤ Short.fee P T C K H σ :=
  mul_nonneg (Short.coefficient_nonneg P T hB hC hK (by positivity))
    (zero_le_one.trans (dyadicCost_ge (half_pos hσ)))

namespace Frame

variable {F : Frame} {T : Rate F.ν} {P : Pricing F.ν B}
    {z : Site} {f : Point 2 → ℝ} {Y : Observable}

theorem Chain.shorten (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hb : l ≤ b) (hd : T.margin*b ≤ d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ho : F.Clear d z Y M) (ω : Point 2 → ℝ) :
    |F.mean f (F.insert l z f ω * Y) - F.mean f (F.insert b z f ω * Y)| ≤
      Short.fee P T C K H σ * Short.residual T a r x d * (b/d)^(σ/2) * M := by
  have hp := hl.positive
  have hb' := hp.trans_le hb
  have hm : b ≤ d := by linarith only [T.margin_mul hb'.le,hd,hb']
  have hd' := hb'.trans_le hm
  have h₀ := h l ⟨le_rfl,hb⟩ l ⟨le_rfl,by linarith only [hp]⟩
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have hM := ho.nonneg
  have hJ := Short.coefficient_nonneg P T hB h₀.cost hK (show 0 ≤ H*34^σ by positivity)
  let J := Short.coefficient P T C K (H*34^σ)
  let G := fun u => F.mean f (F.insert u z f ω * Y)
  let W := J * Short.residual T a r x d * M / d^(σ/2)
  have hW : 0 ≤ W := by
    have h₁ := h₀.size
    unfold W J Short.residual
    positivity
  refine (dyadic hp hb (half_pos hσ.1) hW G ?_).trans_eq ?_
  · intro u v hu huv hv hvu
    have hu' := hp.trans_le hu
    have hbu := huv.trans hv
    have h₂ : T.margin*u ≤ d := (mul_le_mul_of_nonneg_left hbu
      (by linarith only [T.margin_ge])).trans hd
    have h₃ := hl.extend hu (by linarith only [hbu,hm,hs])
    have h₄ : Short.Radii T u d σ :=
      ⟨hu',hbu.trans hm,by linarith only [hs],hσ.1,hσ.2⟩
    have h₅ := (h u ⟨hu,hbu⟩ v ⟨huv,hvu⟩).adjacent_bound h₃ h₂ hs hσ hx
      (hρ.trans (pow_le_pow_left₀ hp.le hu 2)) hk hK hf
      (by positivity : 0 ≤ H*34^σ) (oscillation_of_holder hσ.1 hH hu' hbu hh) ho ω
    have h₆ := h₄.spread h₀.size hr (he.trans hu) huv
    refine h₅.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ hJ) hM).trans_eq ?_)
    rw [div_rpow (hu'.trans_le huv).le hd'.le]
    unfold W J
    ring
  rw [div_rpow hb'.le hd'.le]
  unfold Short.fee W J
  ring

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
