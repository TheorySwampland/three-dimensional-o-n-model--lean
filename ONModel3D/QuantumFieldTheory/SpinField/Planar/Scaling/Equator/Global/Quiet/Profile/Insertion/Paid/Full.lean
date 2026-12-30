module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Full
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The corrected insertion itself has a price on every larger
volume. The outer count is displayed separately because the change
of magnetic units is only compared after the hole is enlarged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Paid)

variable {F : Frame} {T : Rate F.ν} {B C a r x l b d σ K H : ℝ}
    {P : Pricing F.ν B} {z : Site} {f : Point 2 → ℝ}

theorem Transition.paid_end (p : F.Transition T b b C a r x) (hl : F.Ready P b)
    (hd : T.margin*b = d) (hs : 8*d ≤ 1) (hf : PositiveSource f B)
    (z : Site) (ω : Point 2 → ℝ) :
    Paid (F.region z d) (F.site f) (F.insert b z f ω)
      (Short.scalar P T C * (a*d^(-(3+r))) +
        B * P.magnetic * |F.correction b z ω| * d^(-(3/4:ℝ))) := by
  have hb : b ≤ d := (le_mul_of_one_le_left hl.positive.le
    (by linarith only [T.margin_ge] : 1 ≤ T.margin)).trans_eq hd
  have ht := hl.paid_terminal le_rfl hl.small hf p.prepared.scalar.bounded
    p.prepared.inner_scalar z
  have h₁ := ht.mono (mul_le_mul_of_nonneg_left (p.scalar_price hd) P.wall.pos.le)
  have h₂ := (hl.extend hb hs).paid_magnetic hf z
  have h₃ : |F.correction b z ω * f (F.position z)| ≤ |F.correction b z ω| * B := by
    rw [abs_mul,abs_of_nonneg (hf.range _).1]
    exact mul_le_mul_of_nonneg_left (hf.range _).2 (abs_nonneg _)
  have h₄ := (h₂.smul _).mono (mul_le_mul_of_nonneg_right h₃ h₂.nonneg)
  rw [insert_mask]
  exact ((h₁.extend (F.region_mono z hb)).sub h₄).mono (le_of_eq (by unfold Short.scalar; ring))

theorem Chain.paid_full (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hb : l ≤ b) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ω : Point 2 → ℝ) :
    Paid (F.region z d) (F.site f) (F.insert l z f ω)
      (Short.cost P T C K H σ a r x d (F.correction b z ω)) := by
  have hb' := hl.positive.trans_le hb
  have hb₀ : b ≤ d := (le_mul_of_one_le_left hb'.le
    (by linarith only [T.margin_ge] : 1 ≤ T.margin)).trans_eq hd
  have hd' := hb'.trans_le hb₀
  have p := h b ⟨hb,le_rfl⟩ b ⟨le_rfl,by linarith only [hb']⟩
  have hT := p.paid_end (hl.extend hb (by linarith only [hs,hb₀])) hd hs hf z ω
  have hS := h.paid_shorten hl hb hd.le hs hσ hr hx he hρ hk hK hf hH hh ω
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have h₁ := Short.fee_nonneg P T hB p.cost hK hH hσ.1
  have h₂ := p.size
  have h₃ : 0 ≤ Short.residual T a r x d := by unfold Short.residual; positivity
  have h₄ := rpow_le_one (div_nonneg hb'.le hd'.le) ((div_le_one hd').mpr hb₀) (half_pos hσ.1).le
  have h₅ := rpow_le_rpow_of_exponent_ge hd' (by linarith only [hs] : d ≤ 1)
    (by linarith only [T.power.2] : -(3+r) ≤ -(r+T.β))
  have h₆ : Short.residual T a r x d ≤ a*d^(-(3+r)) + exp (-(x/8)) :=
    add_le_add (mul_le_mul_of_nonneg_left h₅ h₂) le_rfl
  have h₇ := hS.mono ((mul_le_of_le_one_right (mul_nonneg h₁ h₃) h₄).trans
    (mul_le_mul_of_nonneg_left h₆ h₁))
  have h₈ : 0 ≤ Short.scalar P T C * exp (-(x/8)) := by
    have := P.wall.pos
    have := p.cost
    unfold Short.scalar
    positivity
  refine (h₇.apply hT).mono ?_
  unfold Short.cost
  linarith only [h₈]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
