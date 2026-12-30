module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Weights
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A moving input is evaluated on the same realization as the
mass of a terminal word. This identifies the limiting letter column
including the part of the word overlapping the template. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical Stress NonGaussian Reference
open Equator.Rigid (normalizedLaw axialUnit Measured Growth axialUnit_limit)
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val vanishing)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Selection.Letter.Packet.Field.Push (probability_abs measurable_probability)
open Selection.Meet.Reading (Hilbert)
open Recovery.Plane (exists_realization)
open Recovery.Letter (Word)
open Recovery.Strong.Mesh (field)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Contact (Follows Words model_positive)
open scoped Topology Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ r : ℝ} {p : RealTest} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m L : ℕ} {R c : Spacing} {I : Type} [Fintype I]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    {v : Model Q Δ m A} (hj : Joint Q) (hm : 8 ≤ width m) (hR : R.val < 1/4096)
    (hc : c.val ≤ R.val) (e : OrthonormalBasis I ℝ (low Q Δ r)) (F : I → readings (chamber 0 c))
    {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}
    (hP : Spin.Joint.Accompanies hν S p Q m L v.W P)

local notation "r₀" => fun n => width (Chain.radius m L n)

private theorem mesh_step (m L n : ℕ) :
    sampleMesh unit (width m * width (Chain.radius m L n)) =
      Meet.Restart.mesh (Chain.radius m L (n+1)) := by
  rw [Chain.radius,← Nat.mul_comm (width (Chain.radius m L n)),← Recovery.Layer.Band.Tree.width_combine]
  refine Subtype.ext ?_
  rw [sampleMesh_val unit (width_pos _)]
  exact one_div _

include hp hw hQ hj hR hP

theorem axis_pair (y : I) {N : ℕ} (x : Word A N) :
    Tendsto (fun n => ∫ σ, spread (grid ((r₀) n) m)
      (rawAt hν hS R e F ((r₀) n) (Pi.single y 1)) σ * (P (n+1)).weight x σ ∂ν.toMeasure)
      (axis ν S p Q m L)
      (𝓝 ⟪(Hilbert.tests v.q).word (box N) x,initial v hm hc F (Pi.single y 1)⟫) := by
  have hm₀ : 1 ≤ m := by unfold width at hm; omega
  have := axis_countable (Q := Q) (L := L) hν hS hp hm₀
  apply tendsto_of_seq_tendsto
  intro j hj'
  let i (n) := width (Chain.radius m L (j n))
  have hi : Tendsto i atTop atTop := (axis_width hm₀ L).comp hj'
  have hi₀ (n) : 0 < i n := width_pos _
  have hA := axis_sample hν hS hp hQ v.system hm₀ R hj'
  have hnext : Tendsto (fun n => j n+1) atTop (axis ν S p Q m L) :=
    (axis_step hν hS hp hQ v.system hm₀ 1).comp hj'
  have hl : Tendsto (fun n => law ν S (probeUnit ν S p) (sampleMesh unit (width m*i n)))
      atTop (𝓝 Q) := by
    refine (axis_sample hν hS hp hQ v.system hm₀ unit hnext).congr fun n => ?_
    rw [Chain.radius,Recovery.Layer.Band.Tree.width_combine,Nat.mul_comm]
  obtain ⟨_,hu⟩ := Growth.of_twist hν Current.bounded_twist
  have hhu := hu.unit hν hS hp hQ
  have hu₀ := axialUnit_limit hν hS hp ((Selection.Network.Eliminate.vanishing R).comp hi) hA hhu
  have ht := (Selection.Network.Eliminate.vanishing unit).comp (tendsto_atTop_mono
    (fun n => Nat.le_mul_of_pos_left (i n) (width_pos m)) hi)
  have ht' := (axialUnit_limit hν hS hp ht hl hhu).1
  obtain ⟨ρ,hρ,π,G,q⟩ := exists_realization (ν := ν) hS ht'
  have hs := hP hnext N x (π := π) (G := G) (ρ := ρ) (by
    have he (n) : Meet.Restart.mesh (Chain.radius m L (j n+1)) = sampleMesh unit (width m*i n) :=
      (mesh_step m L (j n)).symm
    simp_rw [he]
    exact q)
  let Y (n) := (P (j n+1)).weight x
  have hb (n) : Stress.Fixed.IsBoundedObservable (Y n) :=
    ⟨((P (j n+1)).weight_test x).1,1,((P (j n+1)).weight_test x).2⟩
  let Z := probability v.W (box N) x
  have hZ : Measurable Z := measurable_probability v.W _ _
  rw [initial_single,reports_conditional v _ (box N) x]
  exact raw_pair hν hS hp hw hQ v.system hi hi₀ hl q hb hZ hs
    (fun n => ((P (j n+1)).weight_test x).2) (probability_abs _ _ _) hj hc hm hR hu₀.1 e F y

theorem initial_follows {σ : Type*} {l : Filter σ} [l.NeBot] {j : σ → ℕ}
    (ht : Tendsto j l (axis ν S p Q m L)) {q : σ → Letters A} (hq : Words l q v.q)
    {V : ∀ t, Hilbert (q t)} (h₀ : ∀ t S x, 0 < entries (q t) S x)
    {d D : ℝ} (hd : 0 < d) (hb : ∀ᶠ t in l, Decays (q t) 2 d D (canon (h₀ t) (V t)))
    (y : I) (hr : ∀ᶠ t in l, Reads (reader (P (j t+1))) ν (V t)
      (spread (grid ((r₀) (j t)) m) (rawAt hν hS R e F ((r₀) (j t)) (Pi.single y 1)))
      fun _ _ => 0) :
    Follows l q v.q V (initial v hm hc F (Pi.single y 1)) := by
  refine follows_of_box hq h₀ (model_positive v) (k := 1) le_rfl hd hb ?_
  intro N x
  refine ((axis_pair hν hS hp hw hQ hj hm hR hc e F hP y x).comp ht).congr' ?_
  filter_upwards [hr] with t ht'
  exact (weight_identity ht' _ x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
