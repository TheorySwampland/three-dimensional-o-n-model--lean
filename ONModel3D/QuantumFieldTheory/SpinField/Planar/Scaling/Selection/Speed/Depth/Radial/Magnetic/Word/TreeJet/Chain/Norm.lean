module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Trial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the prediction at the next wall with the absolute reading in the present box. The prediction absorbs the fixed cost of the second component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}

structure Balance (a : Rate) (L M ε : ℝ) : Prop where
  multiple : 1 ≤ L
  full : 1 ≤ M
  small : 0 < ε
  bound : M + L*a.q ≤ a.r*L
  margin : (1+L)*ε ≤ a.r
  entry : (1+L)*M ≤ a.r*a.T

namespace Balance

theorem mass (h : Balance a L M ε) : M ≤ a.T := by
  have hm := zero_le_one.trans h.full
  have hl := zero_le_one.trans h.multiple
  exact (le_mul_of_one_le_left hm (le_add_of_nonneg_right hl)).trans
    (h.entry.trans (mul_le_of_le_one_left (zero_le_one.trans a.merge) a.small))

theorem scale (h : Balance a L M ε) : 1 ≤ 1+L :=
  le_add_of_nonneg_right (zero_le_one.trans h.multiple)

theorem choose (hq : 0 < q) (hr : q < r) (hr' : r ≤ 1) (hM : 1 ≤ M) (hC : 1 ≤ C) :
    ∃ a : Rate, a.q = q ∧ a.r = r ∧ a.C = C ∧ ∃ L ε, Balance a L M ε := by
  let L := max 1 (M/(r-q))
  have hl : 1 ≤ L := le_max_left ..
  have hp := hq.trans hr
  have hs : 0 < 1+L := by linarith only [hl]
  let T := max 1 ((1+L)*M/r)
  let a : Rate := ⟨q,r,T,C,1,hq,hr,hr',le_max_left ..,hC,le_rfl⟩
  refine ⟨a,rfl,rfl,rfl,L,r/(1+L),hl,hM,div_pos hp hs,?_,?_,?_⟩
  · change M + L*q ≤ r*L
    have hh := (div_le_iff₀ (sub_pos.mpr hr)).mp (show M/(r-q) ≤ L from le_max_right ..)
    linarith only [hh]
  · exact (mul_div_cancel₀ r hs.ne').le
  · change (1+L)*M ≤ r*T
    rw [mul_comm r]
    exact (div_le_iff₀ hp).mp (le_max_right ..)
end Balance


namespace Balance
variable {w p w' p' : ℝ}

theorem advance (h : Balance a L M ε) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (h₁ : w' ≤ M*p + ε*w + η) (h₂ : p' ≤ a.q*p + ε*w + η) :
    w' + L*p' ≤ a.r*(w + L*p) + (1+L)*η := by
  have hL := zero_le_one.trans h.multiple
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hL,
    mul_le_mul_of_nonneg_right h.bound hp,mul_le_mul_of_nonneg_right h.margin hw]

theorem first (h : Balance a L M ε) (hz : 0 ≤ z)
    (h₁ : w ≤ M*z + η) (h₂ : p ≤ M*z + η) :
    w + L*p ≤ a.r*(a.T*z) + (1+L)*η := by
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans h.multiple),
    mul_le_mul_of_nonneg_right h.entry hz]

end Balance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
