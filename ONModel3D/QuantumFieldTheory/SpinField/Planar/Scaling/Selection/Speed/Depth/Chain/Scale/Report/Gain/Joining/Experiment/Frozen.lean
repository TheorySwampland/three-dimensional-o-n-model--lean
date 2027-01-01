module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Installed

/-! At each fixed outer geometry the position-dependent corrections remain fixed through the inner realization limit. Only the outer limit gives a homogeneous row. -/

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
    {a : Capacity hc F δ H} {q : Law A}

namespace Installed

local notation "l₀" => (atTop : Filter ℕ)
local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

def lift (e : Installed a R q β M l₀) : Installed a R q β M F₀ where
  bound := e.bound
  support := e.support
  old := e.old
  finite j := e.finite j.1
  limit := e.limit
  small j := e.small j.1
  decay := e.decay
  symmetric := e.symmetric
  weak i z x L := by
    refine (e.weak i z x L).comp (show Tendsto Prod.fst F₀ l₀ from ?_)
    refine tendsto_iff_forall_eventually_mem.mpr fun S hS => eventually_curry_iff.mpr ?_
    exact (show ∀ᶠ n in atTop, n ∈ S from hS).mono fun n hn => .of_forall fun _ => hn

theorem lift_rules (e : Installed a R q β M l₀) (n i : ℕ) :
    e.lift.rules (n,i) = e.rules n := rfl

theorem lift_series [Nonempty A] (e : Installed a R q β M l₀) :
    e.lift.series = e.series := rfl

end Installed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
