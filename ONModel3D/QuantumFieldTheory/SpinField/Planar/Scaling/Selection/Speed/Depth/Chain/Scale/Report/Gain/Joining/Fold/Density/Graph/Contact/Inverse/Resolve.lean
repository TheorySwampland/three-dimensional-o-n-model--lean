module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Cancel

/-! Use a left inverse on the synchronized histories to identify a measured column with the analytic response to the same input. The response itself is synchronized, so the extra zero coordinate disappears. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Exterior (matched)
open scoped Topology

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {P Q R S : Family ℕ X (Both E)}

open Move Secant
variable {D H W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q : Family ℕ X H} {o : H} {v : Family ℕ X X}
    {U : H → Both E →L[ℝ] W} {Z : H → D →L[ℝ] Both E} {B : H → D →L[ℝ] W}
    {u : Family ℕ X (Both E →L[ℝ] W)} {z : Family ℕ X (D →L[ℝ] Both E)}
    {b : Family ℕ X (D →L[ℝ] W)} {j : Family ℕ X W} {r : Family ℕ X D}
    {Y : Family ℕ X (Both E)}

theorem synchronized (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 o))
    (hz : Evaluates l w q Z z) (hr : BoundedCoeff l r)
    (h : ∀ᶠ x in 𝓝 o, Exterior.sync.comp (Z x) = Z x) :
    Close l w (Move.read Exterior.sync (Series.apply z r)) (Series.apply z r) := by
  have hs := ((Evaluates.constant (Exterior.sync (E := E))).compose hz hw.zero).close hz hq ho hw h
  exact (fixed_action _ _).symm.trans
    ((chain_apply _ _ _).symm.trans (hs.left (ContinuousLinearMap.id ℝ _) hr))

theorem resolve [CompleteSpace E]
    (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 o))
    (hU : AnalyticAt ℝ U o)
    (hs : ∀ᶠ x in 𝓝 o, (U x).comp Exterior.sync = U x)
    (hl : ∃ L : W →L[ℝ] Both E, L.comp (U o) = Exterior.sync)
    (hZ : ∀ᶠ x in 𝓝 o, Exterior.sync.comp (Z x) = Z x)
    (he : ∀ᶠ x in 𝓝 o, (U x).comp (Z x) = B x)
    (hu : Evaluates l w q U u) (hz : Evaluates l w q Z z) (hb : Evaluates l w q B b)
    (hr : BoundedCoeff l r) (hy : BoundedCoeff l Y)
    (hm : ∀ s n x, matched (Y s n x))
    (h₁ : Modulo l w v (Series.apply u Y) j)
    (h₂ : Modulo l w v j (Series.apply b r)) :
    Modulo l w v Y (Series.apply z r) := by
  have hc := (hu.compose hz hw.zero).close hb hq ho hw he
  have ha : Close l w (Series.apply b r) (Series.apply u (Series.apply z r)) :=
    (hc.symm.left _ hr).trans (chain_apply u z r)
  have h := Exterior.cancel hw hq ho hU Exterior.sync_sync hs hl hu hy
    (apply_bounded hz.bounded hr) ((h₁.trans h₂).trans (ha.modulo v))
  have hv : Close l w Y (Move.read Exterior.sync Y) :=
    Close.of_diag fun s n x => (Exterior.sync_fixed (hm s n (fun _ => x))).symm
  exact (hv.modulo v).trans
    (h.trans ((synchronized hw hq ho hz hr hZ).modulo v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
