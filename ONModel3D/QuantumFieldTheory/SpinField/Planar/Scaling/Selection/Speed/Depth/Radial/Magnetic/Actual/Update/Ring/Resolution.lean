module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose radii and decay at a single order. Neither the choice of
radius nor the moment overhead uses the second law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Filter Finset
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Carrier.Balance
open Real (exp)

variable {d m k s : ℕ} {ρ c δ C D : ℝ}

def denominator (d k : ℕ) : ℝ :=
  (1+(reserve d:ℝ)*(1+(k:ℝ)))*(2*(span d:ℝ))

theorem denominator_pos (d k : ℕ) : 0 < denominator d k := by
  have := span_pos d
  unfold denominator
  positivity

theorem enough (hρ : 0 < ρ) (hs : span d ≤ s)
    (h : ρ*denominator d k ≤ min δ c) :
    (reserve d:ℝ)*(ρ*s) ≤ δ*start d s ∧
      (1+(reserve d:ℝ)*(k:ℝ))*(ρ*s) ≤ c*start d s := by
  have he : (1+(reserve d:ℝ)*(1+(k:ℝ)))*(ρ*s) ≤ min δ c*start d s := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (start_le hs) hρ.le) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    unfold denominator
    ring
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (he.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
    nlinarith only [Nat.cast_nonneg (α := ℝ) (reserve d),Nat.cast_nonneg (α := ℝ) k]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (he.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  nlinarith only [Nat.cast_nonneg (α := ℝ) (reserve d)]

structure Ready (P : Precision) (m d k s : ℕ) (δ D c C ρ : ℝ) : Prop where
  exact : P.reserve = reserve d
  guard : 16 ≤ start d s
  panel : Within P (combine (2*s) m)
  budget : Fibre.Budget P d
  large : D ≤ P.H
  tail : exp (-(δ*start d s)) ≤ P.E
  shield : C*exp (-(c*start d s)) ≤ P.E^(2^d*k)
  error : P.err (Fibre.exponent d+5) ≤ exp (-(ρ*s))

theorem ready (m d k : ℕ) (hδ : 0 < δ) (hc : 0 < c) (D C : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∃ P, Ready P m d k s δ D c C ρ := by
  let ρ := min δ c / denominator d (2^d*k)
  have hρ : 0 < ρ := div_pos (lt_min hδ hc) (denominator_pos ..)
  have ht : Tendsto (fun s : ℕ => ρ*s) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 256),
    ht.eventually (eventual_constant D),ht.eventually (eventual_constant C),
    large_budget d hρ,large_panel m hρ,eventually_ge_atTop (16*span d)]
    with s hx hD hC hb hp hs
  have hv : 16 ≤ start d s := (Nat.le_div_iff_mul_le (span_pos d)).mpr hs
  obtain ⟨h₁,h₂⟩ := enough (k := 2^d*k) (δ := δ) (c := c) hρ (by omega : span d ≤ s)
    (div_mul_cancel₀ _ (denominator_pos _ _).ne').le
  refine ⟨scale d hx,rfl,hv,hp d hx,hb hx,hD,
    Real.exp_le_exp.mpr (neg_le_neg h₁),?_,(scale_error d hx).le⟩
  refine (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans ?_
  change exp (ρ*s)*exp (-(c*start d s)) ≤ exp (-((reserve d:ℝ)*(ρ*s)))^(2^d*k)
  rw [← Real.exp_add,← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
