module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Vacant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Verify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Motion

/-! Simultaneous remote readings for the occupied and vacant parts
of the same sweep on a perturbed real table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network Network.Flow Filter Finset
open Slot (Mass Room pairing)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Report (tile)
open Recovery.Letter (Word)
open Network.Eliminate (low)
open High.Interpret (Stamp)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {Ω : Type*}
    {m M N n l r : ℕ} {a K : ℝ}

structure Screen (F : Frame κ) (Ω : Type*) where
  outside : Ω → Family
  far : ∀ ω, Mark.Book.Remote F (outside ω)
  delay : Ω → ℕ

namespace Screen

variable (C : Screen F Ω) (h : Room F u η γ) (o : F.Tables)
    (Y : Fan F m M N n u) (V : Fin n → Mass F u) (D : Ω → Word A m → ℝ)

def probe (ω : Ω) := Fan.outer h o (C.delay ω) (C.outside ω)

def tests : Tests Ω A (Mass F u) m where
  row := D
  read ω := Y.observe η h.fit.one (C.probe h o ω) V

theorem terminal (ω : Ω) : (C.tests h o Y V D).read ω N = C.probe h o ω := by
  rw [tests]
  change Y.observe η h.fit.one (C.probe h o ω) V N = _
  rw [Fan.observe,dite_eq_right Y.b.terminal.not_ge]

theorem reads (hi : Place.Invariant F (value F.cost F.period_pos o η.width)) :
    Y.Reads η h.fit.one V (C.tests h o Y V D) := by
  intro a c s hs he hk ha ω x
  exact Y.regroup_read hs hk ha η h.fit.one (C.probe h o ω) he
    (Fan.outer_tested _ _ _ _) (Fan.outer_permutes h o _ (C.far ω) hi) V x

end Screen

variable [Fintype κ] {h : Room F u η γ} {o : F.Tables} {v : Table.Map F.Tone}

theorem invariant (t : Stamp h a o v) (hs : Mark.Similar t.L) :
    Place.Invariant F (value F.cost F.period_pos (F.put o η.width v) η.width) := by
  intro q x y hx hy he
  rw [t.reads,High.weight,High.weight,High.marks_motion h.fit q hx hy he,
    Place.invariant h.fit hs t.printed q x y hx hy he]

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : High.Supply κ Q Δ p d u η)

theorem substitutions :
    ∀ᶠ v in 𝓝 X.base, ∀ _ : Stamp X.h X.m.a X.o v, ∀ j,
      Fan.Replaces X.h (X.F.put X.o η.width v) j (X.arc j v) := by
  filter_upwards [X.socket] with v hv t j O hO z
  let o' := X.F.put X.o η.width v
  have hp : pairing X.h.fit.one X.h.upper η O o' (X.F.slice o' η.width) =
      pairing X.h.fit.one X.h.upper η O X.o v := by
    apply ContinuousLinearMap.ext
    intro y
    have ht : Tested (pairing X.h.fit.one X.h.upper η O o' (X.F.slice o' η.width)) :=
      ⟨_,fun _ => rfl⟩
    have ht' : Tested (pairing X.h.fit.one X.h.upper η O X.o v) := ⟨_,fun _ => rfl⟩
    refine congrFun (ht.ext_point η ht' fun w => ?_) y
    rw [Slot.pairing_point,Slot.pairing_point,X.F.put_slice]
  rw [hp]
  exact hv t O hO j z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
