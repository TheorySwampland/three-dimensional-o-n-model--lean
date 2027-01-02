module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Progress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Density
import Mathlib.Tactic.Linarith

/-! Control the whole transferred inner template before expanding any products. Its pointwise bound and support persist through all intervening cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite


open Real (exp log)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {k : ℕ} {σ H E K : ℝ}


theorem guarded (h : Route S d n) (hσ : 0 < σ)
    (hr : d.r = Arm.test σ d.k j) (hn : n ≤ d.m) (hi : i < n) (a : κ) :
    Guard d.k 1 (h.panel n).region (S.transfer (i+1) n (S.inside i a))
      (exp (σ*j)*d.B^d.m) := by
  obtain ⟨f,hf,hb⟩ := (h.stage i hi).seed a
  obtain ⟨g,hg,_⟩ := h.run hf hb hi (by omega)
  have ht := hg.link.left
  rw [hr] at ht
  have h₁ := d.scale
  refine ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans h₁) _),ht.region,?_⟩
  intro y
  exact (Expense.restore hσ d.k j _).trans
    (mul_le_mul_of_nonneg_left ((ht.bound y).trans (pow_le_pow_right₀ h₁ (by omega)))
      (Real.exp_pos _).le)

theorem fourth {Ω : Type} [Fintype Ω] (Q : Model Ω) {Y : Ω → Direction} (hH : 0 ≤ H)
    (h : ∀ x, testNorm k 1 (Y x) ≤ H) :
    BoundedJet (Truncate.baseline Q) k 4 H Y :=
  Moment.uniform _ 4 hH fun x => (abs_of_nonneg (apply_nonneg ..)).trans_le (h x)

theorem guard_le (hσ : σ ≤ 1) (hl : d.m = m*j) :
    exp (σ*j)*d.B^d.m ≤ exp ((1+m*log d.B)*j) := by
  have hp := zero_lt_one.trans_le d.scale
  rw [hl,← Real.exp_log hp]
  simp only [Real.log_exp,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
