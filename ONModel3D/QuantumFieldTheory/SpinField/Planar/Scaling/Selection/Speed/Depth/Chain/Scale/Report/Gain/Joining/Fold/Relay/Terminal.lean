module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Supply the finite lag estimate at every degree, keeping independent prices for the real exterior error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

namespace Route

open Real (exp)

variable (h : Route S d n) {f : (h.panel 0).I → Direction}
    {B R ε K H K₀ H₀ e e₀ : ℝ}

theorem terminal (hb : 0 ≤ B) (hr : 0 ≤ R) (hε : 0 < ε) (ht : d.r = Arm.test ε d.k j)
    (hm : m+n ≤ d.m) (hf : (h.panel 0).Tracked S d m X f)
    (hz : (h.panel 0).charge.mass d.k d.r f ≤ z)
    (ho : Rated S d (h.panel n) O d.k K H) (he : d.Paid K H e)
    (hs : Rated S d (h.panel n) O 0 K₀ H₀) (ha : d.Paid K₀ H₀ e₀) :
    Lag.Terminal S B R O X n d.k (d.rate B)
      (exp (ε*j)*(R^3*d.top K z e*d.rate B^n)) (exp (ε*j)*d.cut K e)
      (d.cut K₀ e₀) 0 := by
  have hn : n ≤ d.m := (Nat.le_add_left ..).trans hm
  refine ⟨?_,?_,?_⟩
  · have h₁ := h.scaled ho he hb hr hm hf hz
    rw [ht] at h₁
    exact (Arm.extract _ hε d.k j).trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  · intro i hi b l _ hl
    have h₁ := h.term ho he hb hn hi b
    rw [ht] at h₁
    rw [mul_assoc]
    exact (extract hε d.k j hl _).trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  intro i hi b
  rw [add_zero,← zero_test d.r]
  exact h.term hs ha hb hn hi b

end Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
