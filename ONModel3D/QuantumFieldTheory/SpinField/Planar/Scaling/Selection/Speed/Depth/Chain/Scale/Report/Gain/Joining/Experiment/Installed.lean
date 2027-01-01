module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Capacity
import Mathlib.Tactic.Linarith

/-! Install corrections with the common tolerance, retaining the exact
pointwise laws and half-floor throughout the finite experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Precision.Activity (size)
open Calibration (Adjustment Children Equivariant Series)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ D F H : ℝ} {R : Adjustment A E m r}
    {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {a : Capacity hc F δ H}

structure Installed (a : Capacity hc F δ H) (R : Adjustment A E m r)
    (p : Law A) (β : Group3 →* Equiv.Perm A) (M : ℕ)
    (l : Filter ι) where
  bound : R.fee ≤ F
  support : Spin.Central m r (rule hc)
  old : Tier.Respects β K
  finite : ι → ℕ → Site → Children A E m
  limit : ℕ → Children A E m
  small : ∀ j i z x, size (finite j i z x) ≤ δ
  decay : ∀ i x, size (limit i x) ≤ δ * (((width m:ℝ)^M)⁻¹)^i
  symmetric : ∀ i, Equivariant β (R.change p (limit i))
  weak : ∀ i z x (L : (A → E) →L[ℝ] ℝ),
    Tendsto (fun j => L (finite j i z x)) l (𝓝 (L (limit i x)))

namespace Installed

variable {p : Law A} (e : Installed a R p β M l)

def rules (j : ι) (i : ℕ) (z : Site) : Word A m → Law A :=
  correction (a.safe R e.bound) a.positive.le le_rfl p (e.finite j i z) (e.small j i z)

def series [Nonempty A] : Series β hc M H :=
  enlargeSeries (Calibration.Adjustment.correct (a.safe R e.bound) a.positive.le le_rfl
    e.old e.support e.limit e.symmetric e.decay).build
    (a.bound _ _ a.positive.le le_rfl e.bound)

theorem half (j : ι) (i : ℕ) (z : Site) (w : Word A m) (x : A) :
    (rule hc 0 w).mass x / 2 ≤ (e.rules j i z w).mass x := by
  have hb := Calibration.Adjustment.small (p := p) (a.safe R e.bound) a.positive.le le_rfl
    (e.finite j i z) (e.small j i z) w x
  change _ ≤ (rule hc 0 w).mass x + R.change p (e.finite j i z) w x
  linarith only [(abs_le.mp hb).1]

theorem calibrated [Nonempty A] (i : ℕ) (z : Site) (w : Word A m) (x : A) :
    Tendsto (fun j => (e.rules j i z w).mass x) l
      (𝓝 ((rule (e.series.interior i) 0 w).mass x)) :=
  Calibration.Adjustment.calibrated (a.safe R e.bound) a.positive.le le_rfl e.old
    e.support e.limit e.symmetric e.decay e.finite e.rules
    (fun _ _ _ _ => Eventually.of_forall fun _ => rfl) e.weak i z w x

end Installed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
