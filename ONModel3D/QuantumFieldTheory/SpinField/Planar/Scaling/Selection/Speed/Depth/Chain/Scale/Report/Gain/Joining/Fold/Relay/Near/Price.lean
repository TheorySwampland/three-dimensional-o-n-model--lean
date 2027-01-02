module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Keep the small last-layer expectation on its true marginal and use the uniform transfer bound only for the preceding sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near

open Filter Finset PowerSeries WordJet TreeJet Real
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {H K E : ℝ}

structure Price (S : System (↥V → A) κ) (d : Fee κ) (P : Panel (↥V → A))
    (O : (↥V → A) → Direction) (K H : ℝ) : Prop where
  guard : Guard d.k d.r P.regionᶜ O H
  reports : ∀ M : ℝ, 0 ≤ M → ∀ f : P.I → Direction, (∀ o, testNorm d.k d.r (f o) ≤ M) →
    testNorm d.k d.r (S.law.law (O*report P.kernel f)) ≤ K*M

theorem Price.tracked (h : Price S d P O K H) (hm : m ≤ d.m)
    {f : P.I → Direction} (hf : P.Tracked S d m X f) :
    testNorm d.k d.r (S.law.law (O*X)) ≤ (H*d.ξ+K)*d.B^m := by
  have he := hf.link.test disjoint_compl_right h.guard
  rw [mul_comm X,mul_comm (report P.kernel f)] at he
  have hb := zero_le_one.trans d.scale
  have ht := he.trans (mul_le_mul_of_nonneg_right (d.prediction hm) h.guard.nonneg)
  have hu := map_add_le_add (testNorm d.k d.r)
    (S.law.law (O*X) - S.law.law (O*report P.kernel f)) (S.law.law (O*report P.kernel f))
  rw [sub_add_cancel] at hu
  refine hu.trans ((add_le_add ht (h.reports _ (pow_nonneg hb m) f hf.bound)).trans ?_)
  rw [add_mul,mul_comm d.ξ]
  exact add_le_add (le_mul_of_one_le_right (mul_nonneg h.guard.nonneg d.positive)
    (one_le_pow₀ d.scale)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near
end
