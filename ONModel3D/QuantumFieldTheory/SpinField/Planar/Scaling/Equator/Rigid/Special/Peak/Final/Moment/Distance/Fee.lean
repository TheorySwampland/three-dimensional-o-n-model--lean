module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Consequence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the three-regime constants into a fixed sixth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {e m ξ α U η T j K₀ C₀ C₁ K₁ : ℝ}
open Filter


theorem gross_price (hx : 1 ≤ X) (ht : 1 ≤ t) (hm : t ≤ X) :
    gross X t ≤ 34*X^6 := by
  have hp := zero_lt_one.trans_le hx
  have hh : X*t*(2*t)^4 ≤ X*X*(2*X)^4 := by gcongr
  have hw : X*X*(2*X)^4 = 16*X^6 := by ring
  have he : X ≤ X^6 := le_self_pow₀ hx (by norm_num)
  have hf : X^2 ≤ X^6 := pow_le_pow_right₀ hx (by norm_num)
  unfold gross
  linarith only [hh.trans_eq hw,he,hf]

def multiplier (Y : Shell ν B g) (U K L β : ℝ) :=
  1 + (10^20*4*Sparse.fee Y U K L + charge β 34)

theorem multiplier_one (Y : Shell ν B g) (hL : 0 ≤ L) (hβ : 0 < β) :
    1 ≤ multiplier Y U K L β := by
  have hh := Sparse.fee_nonneg (U := U) (K := K) Y hL
  have hv := Source.Distant.capacity_pos
  have hm := zero_lt_one.trans_le (Equator.Quiet.Profile.Insertion.dyadicCost_ge hβ)
  unfold multiplier charge
  exact le_add_of_nonneg_right (by positivity)

theorem price (Y : Shell ν B g) (hL : 0 ≤ L) (hβ : 0 < β)
    (hx : 1 ≤ X) (ht : 1 ≤ t) (hm : t ≤ X) (he : K₀*A^C₀ ≤ X) :
    anchor Y U K L K₀ C₀ A + charge β (gross X t) ≤ multiplier Y U K L β * X^6 := by
  have hh := Sparse.fee_nonneg (U := U) (K := K) Y hL
  have hv := Source.Distant.capacity_pos
  have hj := zero_lt_one.trans_le (Equator.Quiet.Profile.Insertion.dyadicCost_ge hβ)
  have h₀ := he.trans (le_self_pow₀ hx (by norm_num : (6:ℕ) ≠ 0))
  have h₁ := mul_le_mul_of_nonneg_left h₀ (by positivity :
    0 ≤ (10:ℝ)^20*4*Sparse.fee Y U K L)
  have h₂ : charge β (gross X t) ≤ charge β 34 * X^6 := by
    have hg := gross_price hx ht hm
    refine (show charge β (gross X t) ≤ charge β (34*X^6) from ?_).trans_eq ?_
    · unfold charge
      gcongr
    unfold charge
    ring
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
