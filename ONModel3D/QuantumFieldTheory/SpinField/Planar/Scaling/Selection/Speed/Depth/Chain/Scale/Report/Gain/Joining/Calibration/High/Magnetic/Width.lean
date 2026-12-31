module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Replacement

/-! The graph width is independent of the spectral window and of the
underlying choice of templates. Change it without changing the frame,
the sheet or the low coordinates of the columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Flow.Joint.Change (exterior)

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

def atWidth (η' : Wide) (hη' : η'.val ≤ 1/10) : Supply κ Q Δ p d u η' := by
  let h : Room X.F u η' (X.F.ratio.val^3) :=
    ⟨X.h.fit,X.h.upper,X.h.lower,hη',X.h.radius,X.h.small⟩
  let m : Panel h X.c (space Q Δ) (low Q Δ p) := {
    t := X.m.t
    f := X.m.f
    g := X.m.g
    D := X.m.D
    a := X.m.a
    L := X.m.L
    α := X.m.α
    β := X.m.β
    π := X.m.π
    i := X.m.i
    embed := X.m.embed
    r := exterior X.F h X.o (X.F.slice X.o η'.width)
    v := table X.m.a X.o η' (X.F.slice X.o η'.width)
    positive := X.m.positive
    radius := X.m.radius
    project := X.m.project
    retract := X.m.retract
    injective := X.m.injective
    control := X.m.control
    split := X.m.split
    direct := table_direct X.valid X.stable η'
    ladder := by rw [X.dilation]; exact table_ladder X.valid X.stable η'
    read := by rw [X.dilation]; exact table_read X.valid X.stable h X.c
    unit := X.m.unit
  }
  exact ⟨X.F,X.N,X.k,h,X.c,m,X.o,X.valid,X.large,X.radius,X.dilation,
    X.projection,X.inclusion,X.stable,rfl,rfl⟩

theorem leg (s : Spectrum Q Δ) (h : Gap σ Q Δ d) (k : ℕ) (i : Fin 2) :
    (X.replacement h s k).leg i (X.replacement h s k).base =
      X.F.ends.unit.val^(-Δ) • point η (X.h.centerLeg X.c i) := by
  change X.h.phi X.c X.o i (X.F.slice X.o η.width) = _
  rw [Room.phi,X.gauge.height]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
