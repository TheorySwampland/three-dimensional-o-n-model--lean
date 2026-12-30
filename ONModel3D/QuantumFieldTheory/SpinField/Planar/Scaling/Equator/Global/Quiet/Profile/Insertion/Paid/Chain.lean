module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Shorten
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the local representatives of the adjacent differences in
one fixed region. The Hölder gain is retained at every physical
separation and at the sampled normalization exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Paid)

variable {F : Frame} {T : Rate F.ν} {B C a r x l b d σ K H : ℝ}
    {P : Pricing F.ν B} {z : Site} {f : Point 2 → ℝ}

theorem Chain.paid_shorten (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hb : l ≤ b) (hd : T.margin*b ≤ d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ω : Point 2 → ℝ) :
    Paid (F.region z d) (F.site f) (F.insert l z f ω - F.insert b z f ω)
      (Short.fee P T C K H σ * Short.residual T a r x d * (b/d)^(σ/2)) := by
  have hp := hl.positive
  have hb' := hp.trans_le hb
  have hm : b ≤ d := by linarith only [T.margin_mul hb'.le,hd,hb']
  have hd' := hb'.trans_le hm
  have h₀ := h l ⟨le_rfl,hb⟩ l ⟨le_rfl,by linarith only [hp]⟩
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have hJ := Short.coefficient_nonneg P T hB h₀.cost hK (show 0 ≤ H*34^σ by positivity)
  let J := Short.coefficient P T C K (H*34^σ)
  let G := fun u => F.insert u z f ω
  let W := J * Short.residual T a r x d / d^(σ/2)
  have hW : 0 ≤ W := by
    have h₁ := h₀.size
    unfold W J Short.residual
    positivity
  refine (Paid.dyadic hp hb (half_pos hσ.1) hW G ?_).mono (le_of_eq ?_)
  · intro u v hu huv hv hvu
    have hu' := hp.trans_le hu
    have hbu := huv.trans hv
    have h₂ : T.margin*u ≤ d := (mul_le_mul_of_nonneg_left hbu
      (by linarith only [T.margin_ge])).trans hd
    have h₃ := hl.extend hu (by linarith only [hbu,hm,hs])
    have h₄ : Short.Radii T u d σ :=
      ⟨hu',hbu.trans hm,by linarith only [hs],hσ.1,hσ.2⟩
    have p := h u ⟨hu,hbu⟩ v ⟨huv,hvu⟩
    have h₅ := p.paid_shorten h₃ h₂ hs hk hK hf (oscillation_of_holder hσ.1 hH hu' hbu hh) ω
    have h₆ := h₄.spread h₀.size hr (he.trans hu) huv
    have h₇ := p.shortCost_le h₃ h₄ hx (hρ.trans (pow_le_pow_left₀ hp.le hu 2)) hB hK
      (by positivity : 0 ≤ H*34^σ) (E := H*34^σ*u^σ) le_rfl
    refine h₅.mono (h₇.trans ((mul_le_mul_of_nonneg_left h₆ hJ).trans_eq ?_))
    rw [div_rpow (hu'.trans_le huv).le hd'.le]
    unfold W J
    ring
  rw [div_rpow hb'.le hd'.le]
  unfold Short.fee W J
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
