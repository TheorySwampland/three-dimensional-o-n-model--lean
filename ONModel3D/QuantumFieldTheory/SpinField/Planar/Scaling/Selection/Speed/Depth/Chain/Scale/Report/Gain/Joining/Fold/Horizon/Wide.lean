module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Reserve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual depth is little-o of the retained common depth. Thus
an order bound by the actual depth suffices for all fixed displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Integrability (cap shorten)
open scoped Topology Classical

variable {w J a : ℕ → ℝ} {R S : ℕ → ℕ} {g l : Filter ℕ}
    {H B P : ℕ} {C c : ℝ}

structure Wide (g l : Filter ℕ) (w J a : ℕ → ℝ) (R S : ℕ → ℕ) : Prop where
  positive : PositiveScale g w
  common : Common g w J
  spatial : J ≤ (fun s => (cap S s:ℝ))
  temporal : J ≤ (fun s => (cap (reserve R) s:ℝ))
  sub : l ≤ g
  active : PositiveScale l a
  order : window a =O[l] fun s => (actual w J s:ℝ)

namespace Wide

variable (h : Wide g l w J a R S)
include h

theorem small : window a =o[l] J :=
  h.order.trans_isLittleO ((Meet.Weight.separation h.positive h.common.nonneg h.common.room).2.2.mono h.sub)

theorem fit (Z : ℝ) : ∀ᶠ s in l, Z * window a s ≤ J s := by
  filter_upwards [(h.small.const_mul_left Z).bound one_pos,
    h.common.nonneg.filter_mono h.sub] with s hs hn
  rw [Real.norm_of_nonneg hn,one_mul] at hs
  exact (le_abs_self _).trans hs

theorem displacement (H : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s →
      i.natAbs ≤ cap S s ∧ i.natAbs ≤ cap (reserve R) s := by
  filter_upwards [h.fit H] with s hs i hi
  exact ⟨Nat.cast_le.mp (hi.trans (hs.trans (h.spatial s))),
    Nat.cast_le.mp (hi.trans (hs.trans (h.temporal s)))⟩

theorem shifted (H : ℕ) (Z : ℝ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s →
      Z * window a s ≤ R (move i s) := by
  filter_upwards [h.displacement H,h.fit (2*Z+2),h.active.large] with s hi hs hw i he
  have hd := hs.trans ((h.temporal s).trans (cap_le R (hi i he).2))
  linarith only [hd,hw]

theorem move_eventually {Q : ℕ → Prop} (hq : ∀ᶠ s in g, Q s) (H : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s → Q (move i s) := by
  filter_upwards [h.fit (H+1),h.active.large,(h.common.within Q hq).filter_mono h.sub]
    with s hd hw hr i hi
  have hn : Nat.dist s (move i s) ≤ i.natAbs := by unfold Nat.dist move; omega
  apply Depth.inside
  exact hn.trans_lt ((Nat.cast_lt (α := ℝ)).mp (by linarith only [hd,hw,hr,hi]))

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end
