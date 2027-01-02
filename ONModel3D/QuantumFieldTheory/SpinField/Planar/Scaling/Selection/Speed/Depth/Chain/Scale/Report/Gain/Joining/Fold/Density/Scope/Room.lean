module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two successive buffers fit arbitrary fixed multiples of the previous box, as well as the squared observation width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

theorem widen (ha : PositiveScale l a) (b P : ℕ) :
    ∀ᶠ s in l, radius a b s ≤ radius a (b+2) s ∧
      P*(1+radius a b s) ≤ radius a (b+2) s := by
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop (3*(P:ℝ))] with s hs ht
  have hw := zero_le_one.trans hs
  have he : 1 ≤ exp (b*window a s) := Real.one_le_exp (by positivity)
  have h₁ : 3*P ≤ exp (2*window a s) := by
    linarith only [ht,hw,Real.add_one_le_exp (2*window a s)]
  have h₂ : (radius a b s:ℝ) ≤ exp (b*window a s)+1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  constructor
  · exact Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right b 2)) hw))
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  rw [add_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  have hx : 1+(radius a b s:ℝ) ≤ exp (b*window a s)*3 := by linarith only [h₂,he]
  exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P)).trans_eq (by ring)

theorem square (ha : PositiveScale l a) (b : ℕ) :
    ∀ᶠ s in l, window a s ^ 2 ≤ (radius a (b+2) s:ℝ) := by
  have he := ha.spatial (fun s => window a s ^ 2) 2 (.of_forall fun _ => le_rfl)
    ((b+2:ℕ):ℝ) (by positivity)
  exact he.mono fun _ hs => hs.trans (Nat.le_ceil _)

theorem depth (ha : PositiveScale l a) (b d : ℕ) :
    ∀ᶠ s in l, d * window a s ≤ (radius a (b+2) s:ℝ) := by
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop d,square ha b] with s hs ht he
  exact (mul_le_mul_of_nonneg_right ht (zero_le_one.trans hs)).trans (by rwa [← sq])

theorem tail (ha : PositiveScale l a) {c : ℝ} (hc : 0 < c) :
    Rapid l a (fun s => exp (-(c*window a s ^ 2))) := by
  intro D _
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop (D/c)] with s hs ht
  have hh := (div_le_iff₀ hc).mp ht
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  exact (mul_le_mul_of_nonneg_right hh (zero_le_one.trans hs)).trans_eq (by ring)

theorem fits (h : Window l a R S) {F : ℕ → ℕ} (hf : Bounded l a (fun s => (F s:ℝ))) :
    ∀ᶠ s in l, F s ≤ S s := by
  obtain ⟨b,_,hb⟩ := Actual.Ancestor.Horizon.enlarge h.live 0 hf
  filter_upwards [hb,h.space b] with s hs ht
  exact ((Nat.cast_le (α := ℝ)).mp (hs.trans (Nat.le_ceil _))).trans ht

theorem starts (h : Window l a R S) (d : ℕ) :
    ∀ᶠ s in l, d*window a s < R s := by
  filter_upwards [(h.time.const_mul_left ((d:ℝ)+1)).bound one_pos,h.live.large] with s hs hl
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  have he := (le_abs_self _).trans hs
  linarith only [he,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
