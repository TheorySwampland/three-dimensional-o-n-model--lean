module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine local support, distant tests, screening and the final cut in one visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {Z T P N Y₁ Y₂ Z₁ Z₂ ε η C₀ C₁ K₀ K₁ δ γ : ℝ} {j b₀ : ℕ}

namespace Limit

variable (h : Limit C₀ C E K N T Z ε η b₀ j) (u : Range 1 ρ L c x m)
    (v : Two ε C₀ (a^2*N) ρ L c x V)

include h u v

omit v in
theorem scale_le (a : ℝ) :
    T*a^2 * ρ^(11/5:ℝ)*L^E ≤ T * scale a 1 ρ L 1 E := by
  have hh := h.full
  have ht := h.pos
  have hu := u.unit.1
  have hl := u.size
  have hm : T ≤ T*((1+1)*E) :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hh]))
  unfold scale
  rw [one_pow,inv_one,one_rpow,one_rpow]
  rw [mul_comm T (a^2)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (sq_nonneg a)) (by positivity : 0 ≤ ρ^(11/5:ℝ)))
      (by positivity : 0 ≤ L^E)).trans_eq (by ring)

theorem integrated (hf : ρ = 1 → min ‖c‖ ‖x-c‖ ≤ 5*L → 20 ≤ min (depth x) L →
    |V| ≤ Z*a^2*high K C ρ L c x^b₀/min (depth x) L ^ j) :
    Price j E T ε 1 a 1 ρ L c x V := by
  have hn := h.norm
  have hv := v.mono u.unit.1 u.size (by positivity) (le_refl ε) h.previous
    (mul_le_mul_of_nonneg_left h.paid (sq_nonneg a))
  have hs := h.scale_le u a
  have hd := depth_pos c
  have hh := depth_pos x
  have hl := u.size
  rw [mul_comm (a^2) T] at hv
  refine ⟨hv.1.trans (mul_le_mul_of_nonneg_right hs (by positivity)),?_,?_⟩
  · have h₂ := hv.2
    rw [mul_rpow (zero_le_one.trans hl) hd.le,← mul_assoc _ _ (depth c^E)] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (by positivity)) (by positivity))
  intro hρ hm
  have hx := h.screen_bound u v hρ (hf hρ hm)
  subst ρ
  rw [one_rpow,mul_one] at hs
  rw [mul_rpow (zero_le_one.trans hl) (mul_nonneg hd.le hh.le),
    ← mul_assoc _ _ ((depth c*depth x)^E)] at hx
  exact hx.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity))

end Limit

theorem certify (h : Limit C₀ C E K N T Z ε η b₀ j)
    (hb : Baseline F w a m ε C₀ N) (he : Extra F w a m K C η Z b₀ j)
    (hs : Shrunk F w j a m C₁ K₁) (_hK : 1 ≤ K₁)
    (hx : K₁ ≤ T) (hc : C₁ ≤ E) : Gain F w j a m ε E T := by
  intro ρ L c x u ω g s hg
  constructor
  · intro J hj i
    have hv := hb _ _ _ _ u _ _ s hg J hj i
    obtain ⟨hu,hy⟩ := he _ _ _ _ u _ _ s hg J hj i
    exact ⟨h.integrated u hv hy,fun R hr hz => h.support u hv hr (fun hR => hu R hR hz)⟩
  intro hρ r hr hL h₁ h₂ i
  subst ρ
  have hl := u.size
  have ht := h.pos
  refine (hs _ _ _ u _ _ s hg r hr hL h₁ h₂ i).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hx (sq_nonneg a))
      (rpow_le_rpow_of_exponent_le hl hc) (by positivity) (by positivity)) (by positivity)

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
