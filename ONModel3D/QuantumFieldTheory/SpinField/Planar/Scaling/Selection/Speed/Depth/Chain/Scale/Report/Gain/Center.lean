module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The last improvement gives the distance at the center
and a small relative error for each fixed shift there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Filter Real Reference
open Residue.Sheet (Point)
open Meet (PositiveScale window)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m k a : ℕ} {L κ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {u : Letters A} {p q : ℕ → ℤ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}

def Center (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (D : Detector A X)
    (p q : ℕ → ℤ → Letters A) (k a a₀ : ℕ) (C : ℝ) : Prop :=
  ∀ L : ℝ, ∀ N : ℕ, ∀ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ s in sample l w m L,
    near p q a₀ C s →
    strong k a p q s.1.1 s.1.2.val ≤ B * price D p q s ∧
    ∀ t : ℤ, t.natAbs ≤ N →
      ‖gap D p q s.1.1 (s.1.2.val+t) - signal D p q s‖ ≤
        ε * ‖signal D p q s‖ + B * s.2 ^ 2

theorem Improve.center (h : Improve l w m D p q)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hw : PositiveScale l w)
    (hr : Reaches l w m D p q (3/4)) (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, 4 ≤ a ∧ ∀ a₀ : ℕ, 4 ≤ a₀ → ∃ C > (0:ℝ), Center l w m D p q k a a₀ C := by
  obtain ⟨k',hk',B',hB',hout⟩ := h k hk 1 one_pos (3/4) ⟨by norm_num,le_rfl⟩ 1 one_pos
  obtain ⟨a',ha',h₁⟩ := hr k' hk' B' hB'
  obtain ⟨a,ha,h₂⟩ := hout a' ha'
  refine ⟨a,ha,?_⟩
  intro a₀ ha₀
  obtain ⟨C,hC,hwindow⟩ := h₁ a₀ ha₀
  refine ⟨C,hC,?_⟩
  intro L N ε hε
  obtain ⟨R,hR,hstep⟩ := h₂ L N (ε/2) (half_pos hε)
  obtain ⟨δ,hδ,hsmall⟩ := last (half_pos hε) hR
  have hD := price_scale hp hq hw D m L
  refine ⟨R+ε/2,by positivity,?_⟩
  filter_upwards [hwindow L,hstep,hD.pos,hD.large,hD.zero.eventually_le_const hδ]
    with s hi hu hd hlarge hd' hnear
  obtain ⟨hctrl,hshift⟩ := hu (hi hnear)
  have herr := hsmall _ hd hd'
  constructor
  · have hj : ((0:ℤ).natAbs:ℝ) ≤ 1 * (1-log (price D p q s)) := by
      rw [Int.natAbs_zero,Nat.cast_zero,one_mul]
      exact zero_le_one.trans hlarge
    have ht := hctrl 0 hj
    rw [add_zero,Int.natAbs_zero,Nat.cast_zero,mul_zero,exp_zero,mul_one,mul_add] at ht
    exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg s.2)) hR.le) herr).trans_eq (add_mul _ _ _).symm)
  intro t ht
  refine (hshift t ht).trans ?_
  have he := add_le_add (le_refl (ε/2 * ‖signal D p q s‖)) herr
  refine he.trans ?_
  unfold price
  linarith only [mul_nonneg hR.le (sq_nonneg s.2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
