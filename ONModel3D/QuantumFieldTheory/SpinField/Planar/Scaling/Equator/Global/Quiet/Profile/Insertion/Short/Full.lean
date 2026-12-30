module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Counter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complete single-end estimate with the contact coefficient
shown explicitly at the outer hole. The same scale is used for the
scalar price and the exterior support of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Real Set Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {ν : State} {B C K H a r x l b d σ M : ℝ}

def Short.cost (P : Pricing ν B) (T : Rate ν) (C K H σ a r x d c : ℝ) :=
  (Short.scalar P T C + Short.fee P T C K H σ) * (a*d^(-(3+r)) + exp (-(x/8))) +
    B * P.magnetic * |c| * d^(-(3/4:ℝ))

namespace Frame

variable {F : Frame} {T : Rate F.ν} {P : Pricing F.ν B} {f : Point 2 → ℝ}
    {z : Site} {Y : Observable}

theorem Chain.full (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hb : l ≤ b) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ho : F.Clear d z Y M) (ω : Point 2 → ℝ) :
    |F.mean f (F.insert l z f ω * Y)| ≤
      Short.cost P T C K H σ a r x d (F.correction b z ω) * M := by
  have hb' := hl.positive.trans_le hb
  have hb₀ : b ≤ d := (le_mul_of_one_le_left hb'.le
    (by linarith only [T.margin_ge] : 1 ≤ T.margin)).trans_eq hd
  have hd' := hb'.trans_le hb₀
  have p := h b ⟨hb,le_rfl⟩ b ⟨le_rfl,by linarith only [hb']⟩
  have hT := p.terminal (hl.extend hb (by linarith only [hs,hb₀])) hd hs hf ho ω
  have hS := h.shorten hl hb hd.le hs hσ hr hx he hρ hk hK hf hH hh ho ω
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have h₁ := Short.fee_nonneg P T hB p.cost hK hH hσ.1
  have h₂ := p.size
  have h₃ : 0 ≤ Short.residual T a r x d := by unfold Short.residual; positivity
  have h₄ := rpow_le_one (div_nonneg hb'.le hd'.le) ((div_le_one hd').mpr hb₀) (half_pos hσ.1).le
  have h₅ := rpow_le_rpow_of_exponent_ge hd' (by linarith only [hs] : d ≤ 1)
    (by linarith only [T.power.2] : -(3+r) ≤ -(r+T.β))
  have h₆ : Short.residual T a r x d ≤ a*d^(-(3+r)) + exp (-(x/8)) :=
    add_le_add (mul_le_mul_of_nonneg_left h₅ h₂) le_rfl
  have h₇ := hS.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (mul_nonneg h₁ h₃) h₄).trans
      (mul_le_mul_of_nonneg_left h₆ h₁)) ho.nonneg)
  have h₈ := abs_sub_le (F.mean f (F.insert l z f ω * Y)) (F.mean f (F.insert b z f ω * Y)) 0
  rw [sub_zero,sub_zero] at h₈
  have h₉ : 0 ≤ Short.scalar P T C * exp (-(x/8)) * M := by
    have := P.wall.pos
    have := p.cost
    have := ho.nonneg
    unfold Short.scalar
    positivity
  unfold Short.cost
  linarith only [h₇,h₈,h₉,hT]

theorem Chain.one (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hb : l ≤ b) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ω : Point 2 → ℝ) :
    |F.one l z f ω| ≤ Short.cost P T C K H σ a r x d (F.correction b z ω) := by
  simpa only [mul_one] using! h.full hl hb hd hs hσ hr hx he hρ hk hK hf hH hh
    (Clear.one F d z) ω

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
