module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the compensated increments while retaining the single local
dose in the coefficient of the geometric series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_zero expense)
open Equator.Quiet.Profile.Insertion.Frame (transferCost)
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

namespace Dose

theorem sum (h : Dose F z f g B r d) (p : F.Chain T C a q x l b)
    (hl : F.Ready P l) (hb : l ≤ b) (hw : T.margin*b ≤ w) (hs : 8*w ≤ 1) (ht : 4*w ≤ r)
    (hσ : σ ∈ Ioc 0 T.E.α) (hq : q ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |g y - g (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ω : Point 2 → ℝ) :
    Paid (F.region z w) (F.site f) (F.insert l z f ω - F.insert b z f ω)
      (d * (Short.fee P T C K H σ * Short.residual T a q x w * (b/w)^(σ/2))) := by
  have hp := hl.positive
  have hb' := hp.trans_le hb
  have hm : b ≤ w := by linarith only [T.margin_mul hb'.le,hw,hb']
  have hw' := hb'.trans_le hm
  have h₀ := p l ⟨le_rfl,hb⟩ l ⟨le_rfl,by linarith only [hp]⟩
  have hB := (h.source.range 0).1.trans (h.source.range 0).2
  have hJ := Short.coefficient_nonneg P T hB h₀.cost hK (show 0 ≤ H*34^σ by positivity)
  let J := Short.coefficient P T C K (H*34^σ)
  let W := d*J * Short.residual T a q x w / w^(σ/2)
  have hW : 0 ≤ W := by
    have h₁ := h₀.size
    have hd := h.size.1
    unfold W J Short.residual
    positivity
  refine (Paid.dyadic hp hb (half_pos hσ.1) hW (fun u => F.insert u z f ω) ?_).mono (le_of_eq ?_)

  · intro u v hu huv hv hvu
    have hu' := hp.trans_le hu
    have hbu := huv.trans hv
    have h₂ : T.margin*u ≤ w := (mul_le_mul_of_nonneg_left hbu
      (by linarith only [T.margin_ge])).trans hw
    have h₃ := hl.extend hu (by linarith only [hbu,hm,hs])
    have h₄ : Short.Radii T u w σ :=
      ⟨hu',hbu.trans hm,by linarith only [hs],hσ.1,hσ.2⟩
    have hy := p u ⟨hu,hbu⟩ v ⟨huv,hvu⟩
    have h₅ := h.step hy h₃ h₂ hs ht hk hK (Frame.oscillation_of_holder hσ.1 hH hu' hbu hh) ω
    have h₆ := h₄.spread h₀.size hq (he.trans hu) huv
    have h₇ := hy.shortCost_le h₃ h₄ hx (hρ.trans (pow_le_pow_left₀ hp.le hu 2)) hB hK
      (by positivity : 0 ≤ H*34^σ) (E := H*34^σ*u^σ) le_rfl
    refine h₅.mono ((mul_le_mul_of_nonneg_left
      (h₇.trans (mul_le_mul_of_nonneg_left h₆ hJ)) h.size.1.le).trans_eq ?_)
    rw [div_rpow (hu'.trans_le huv).le hw'.le]
    unfold W J
    ring
  rw [div_rpow hb'.le hw'.le]
  unfold Short.fee W J
  ring

end Dose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
