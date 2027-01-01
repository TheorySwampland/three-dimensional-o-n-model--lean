module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Wide

/-! Choose one depth with room for both the shifted jets and the lattice comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration

open Filter Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {st : Stationary V}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}
    (C : Calibration hν ε δ M st g w Z hκ r f)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Asymptotics
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Integrability (cap shorten)
open Ancestor.Horizon (Wide)

structure Window (J : ℕ → ℝ) : Prop where
  common : Common g w J
  spatial : J ≤ fun s => (cap C.S s:ℝ)
  temporal : J ≤ fun s => (cap (Ancestor.Horizon.reserve C.R) s:ℝ)
  room : Offset.Room g w J C.R

theorem select {J₀ : ℕ → ℝ} (hj : Common g w J₀) :
    ∃ J ≤ J₀, C.Window J := by
  obtain ⟨I,hI,hc,hs,ht⟩ := Ancestor.Horizon.choose C.geometry C.axis.speed hj
  have hw := Offset.time_room C.axis.speed hc C.geometry.buffer
  have he := Integrability.shorten_le (Offset.ceiling C.R) I
  exact ⟨_,he.trans hI,hw,he.trans hs,he.trans ht,
    Offset.within_time C.axis.speed hw (Integrability.shorter _ _) C.geometry.hr⟩

variable {C}

theorem Window.wide (h : C.Window J) {a : ℕ → ℝ} (hl : l ≤ g)
    (hp : PositiveScale l a) (ho : window a =O[l] fun s => (actual w J s:ℝ)) :
    Wide g l w J a C.R C.S :=
  ⟨C.axis.speed,h.common,h.spatial,h.temporal,hl,hp,ho⟩

theorem Window.space (h : C.Window J) :
    Offset.Space V g w Z st.coordinates.detector hκ r f C.S (Jet.row C.R C.F) J :=
  ⟨ν,hν,ε,δ,C.L,C.W,C.R,C.a,C.hz,C.hh,lower C.geometry (le_max_right ..),h.room,
    C.traced,C.omitted,C.positive,C.axis,C.data,C.u,C.b,C.ρ,C.Y,C.F,C.series,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
