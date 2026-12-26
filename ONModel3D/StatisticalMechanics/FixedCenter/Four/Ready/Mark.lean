module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Result

/-! The probability of rejecting one edge and the expected total number
of rejections on the common mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready

open MeasureTheory Four.Stream
open Regime (C b R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type}
  {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem reject (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e) (e : E) :
    (∫ x, Resample.reject G v (Ito.size (b t) n) (C G.β t) (C G.β t ^ 2) (R G.β t) e x
      ∂Tilted.law G v (2*n) (Ito.size (b t) n)) ≤ t^60 :=
  (Rare.bound (b := b t) (C := C G.β t) (valid r hv hn) (hr e) r.time r.unit
    (Ito.time_last (b t) hn).le r.buffer).trans r.rare

theorem count (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e) :
    (∫ z, Reload.count z ∂joint G v t n) ≤ Fintype.card E * t^60 :=
  (valid r hv hn).count_le (reject r hv hn hr)

theorem joint_probability (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n) :
    IsProbabilityMeasure (joint G v t n) :=
  (valid r hv hn).joint_probability _

theorem probability [DecidableEq V] (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n) :
    IsProbabilityMeasure (law G v t n) :=
  (valid r hv hn).probability _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready
end
