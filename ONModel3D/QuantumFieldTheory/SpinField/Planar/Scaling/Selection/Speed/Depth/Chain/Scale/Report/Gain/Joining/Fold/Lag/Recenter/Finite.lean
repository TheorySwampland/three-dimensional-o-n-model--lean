module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Field

/-! Recover the translated inserted column from evaluations on one shared panel. The power requested in that comparison is chosen before the common depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Selection.Path Selection.Path.Series Network

variable {X ι : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w J : ℕ → ℝ} {d : ℕ → X}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

def CommonValues (l : Filter ℕ) (w : ℕ → ℝ) (d : ℕ → X)
    (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) : Prop :=
  ∀ N b : ℕ, ∀ᶠ D in atTop, ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ i ≤ depth w b s, ∀ y, ‖y‖ ≤ w s →
    let j := depth w D s
    ‖(K i j (s+1)).partialSum (m+1) y - (K i j s).partialSum (m+1) (d s+y)‖ ≤ w s^N

theorem finite (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hK : RefinedField l w J K)
    (hg : Lag.Growth l w J K) {k : ℕ} (hk : k ≠ 0)
    (hd : ∀ᶠ s in l, ‖d s‖ ≤ w s)
    (he : CommonValues l w d K) (n N b : ℕ) :
    ∀ᶠ m in atTop, OnWindow l w k n N b
      (centeredError (lagCut w J (rawColumn w J K)) d m n) := by
  apply Eventually.mono _ (fun _ h => cut_centered hw hJ hn h)
  apply displace hw hJ hn hK hg hk hd
  filter_upwards [he (N+n) b] with D hD
  filter_upwards [hD,eventually_ge_atTop n] with m hm hM
  exact interpolate hw hk (depthRow w K D 0 0 0) (depthRow w K D 1 0 0) hM hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
