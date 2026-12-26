module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Coin
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Reading

/-! One-site prediction bounds at each visit, including visits to undecided sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate Stage Precise LeeYang PhaseDiagram MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b c : Fin N} {β u s h : ℝ} {k R : ℕ}

theorem bounds (hβ : 0 < β) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : Pressure.Window β a b k u s h) (P : Plan (DyadicTorus k) R)
    (i : Fin R) (x : DyadicTorus k) (ω : Tape (DyadicTorus k) R) (σ : Vertex (DyadicTorus k) → Spin N) :
    let H := dyadicAction β a b k s h
    0 ≤ X hab H P i x ω σ ∧ X hab H P i x ω σ ≤ 1 ∧
      X hab H P i x ω σ ^ 4 ≤ A hab H P i x ω σ ∧ 0 ≤ Z hab H P i c x ω σ := by
  let S := pre hab (dyadicAction β a b k s h) P ω (P.atSite i x) σ
  have hp := Record.abs_look_le hab (S := S) (Variance.continuous_dyadic β a b k s h)
    (Variance.continuous_coordinate (Sum.inr x : Vertex (DyadicTorus k)) a) (Variance.abs_coordinate_le (Sum.inr x : Vertex (DyadicTorus k)) a) σ
  exact ⟨Compare.dyadic_look_nonneg hab hβ.le w.plane w.hpos.le k S σ (.inr x),
    (abs_le.mp hp).2,
    Compare.dyadic_look_pow_four_le hab hβ.le w.plane w.hpos.le k S σ (.inr x),
    (Compare.dyadic_look_factor hab hβ.le w.plane w.hpos.le k S σ hac.symm hbc.symm (.inr x)).1⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
