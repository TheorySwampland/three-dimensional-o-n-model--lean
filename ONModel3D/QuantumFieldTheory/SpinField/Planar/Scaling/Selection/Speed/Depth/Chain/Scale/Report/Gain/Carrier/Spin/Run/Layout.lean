module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Natural

/-! Use the very same unprojected measurements for the axis
pairings and for the finite history. The projection in the
coefficient map does not change any recorded matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Critical Stress NonGaussian Reference
open Equator.Rigid (normalizedLaw Measured)
open Selection.Network.Height.Window (readings inner outer synth)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Selection.Meet.Reading (Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Contact (Follows Words model_positive)
open ContinuousLinearMap (adjoint)
open scoped Topology Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ r : ℝ} {p : RealTest} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m L : ℕ} {R c : Spacing} {I : Type} [Fintype I] [FiniteDimensional ℝ (low Q Δ r)]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (K : Channel (width m) A) (β : Group3 →* Equiv.Perm A) (q : ℕ → Letters A)
    (P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i))
    (e : OrthonormalBasis I ℝ (low Q Δ r)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit)) {κ C : ℝ}

def layout (R : Spacing) (hκ : 0 < κ) (hC : 0 < C) (δ η : ℝ) :
    Measurement I ν K β q where
  law := Spin.uniform A
  flat _ _ := rfl
  κ := κ
  δ := δ
  C := C
  η := η
  positive := hκ
  amplitude := hC
  ℓ i := Chain.radius m L i
  P := P
  low i := rawAt hν hS R e F (width (Chain.radius m L i))
  coef i := coefAt hν hS R e F Y (width (Chain.radius m L i))
  add _ := rawAt_add hν hS R e F _
  smul _ := rawAt_smul hν hS R e F _
  even _ := rawAt_even hν hS R e F _
  support _ := rawAt_support hν hS R e F _

theorem matched (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (v : Model Q Δ m A) (hj : Joint Q) (hm : 8 ≤ width m)
    (hR : R.val < 1/4096) (hc : c.val ≤ R.val) (hc₁ : c.val ≤ 1)
    (hP : Spin.Joint.Accompanies hν S p Q m L v.W P)
    (hq : Words (axis ν S p Q m L) q v.q)
    (hclose : ‖(adjoint (synth e (Selection.Network.Height.Window.outer v.system ∘ Y))).comp
      (synth e (Selection.Network.Height.Window.inner v.system hc₁ ∘ F))-1‖ ≤ 1/4)
    (hκ : 0 < κ) (hC : 0 < C) (δ η : ℝ) :
    Matched (layout hν hS K β q P e F Y R hκ hC δ η) (axis ν S p Q m L) v.q
      (fixedMatrix v.system hj v.orthogonal hm hc e F Y) (Signal.initial v hm hc F) := by
  refine ⟨hq,?_,?_⟩
  · intro ι G a i ha x t
    exact Signal.axis_kernel hν hS hp hQ v.system (by unfold width at hm; omega)
      hw hj v.orthogonal hm hR hc hc₁ e F Y hclose (a := a) (i := i) ha x t
  intro ι G _ i hi p₁ hp₁ W h d D hd hb x hr
  exact Signal.initial_follows hν hS hp hw hQ hj hm hR hc e F (v := v) hP hi hp₁ (V := W) h hd hb x hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
