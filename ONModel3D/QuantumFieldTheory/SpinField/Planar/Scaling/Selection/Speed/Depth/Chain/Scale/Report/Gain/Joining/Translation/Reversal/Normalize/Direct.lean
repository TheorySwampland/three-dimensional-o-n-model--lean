module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer

/-! Apply the unstripped continuation at the real observation price after the final direct transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology
open Acceleration.Register (Geometry)
open Direct (Bill)

variable {t : ℂ} {s : ℝ} {D P : ℂ → ℂ} {a : ℝ → ℂ}
    {G L : ℂ → Finset Site → ℂ} {g f : Finset Site → ℂ}
    {m N : ℕ} {H r u δ κ v B y : ℝ} {V : ℕ → Finset Site} {M : Finset Site}
    {w : ℕ → Finset Site → ℂ} {A : Type} [MeasurableSpace A] {Z : Tilt A}

theorem Represents.direct
    (hd : Represents Z.zone s a D G) (hp : Represents Z.zone s a P L)
    (hs : 0 < s) (ht : t ∈ ball (0:ℂ) s) (hne : D t ≠ 0)
    (hg : Restores Z.zone t G g) (hf : Restores Z.zone t L f)
    (h : Bill m H V N Z M t g f w κ v B y)
    (geo : Geometry m H r u δ) (hy : 1 ≤ y) :
    P t / D t = evaluate t f Z.zone / evaluate t g Z.zone := by
  rw [div_eq_div_iff hne (h.nonzero geo hy),← hg.sum,← hf.sum]
  exact hd.cross hp hs ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
