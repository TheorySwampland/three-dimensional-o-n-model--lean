module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Measured.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Result

/-! Apply the internal parity and vacuum tests of the measured family
to every modular chart at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Measured

open Critical Critical.Interaction Filter Set Metric MeasureTheory
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Scalar (Test Placement generated generators)
open Loop.Ratio (radius)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {Q : FieldLaw 2} {c Δ B : ℝ} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hB : 1 ≤ B}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {x : H} {z : ℝ × ℝ}
    {t b₀ δ i o : ℝ} {p₀ : ℂ}
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "C₀" => Mode.core s c
local notation "M₀" => Table.net G z
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "w₀" => Level.orbit z • p₀
local notation "R₀" => Level.orbit z * b₀
local notation "F₀" => Window.innerForm M₀ G.vacuum (radius z) (Dyadic.step t) p₀ b₀ i o
local notation "W₀" => Echo.amplitude j G.vacuum F₀ (c := c)
variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0:Field 2))
    (sample : Echo.Sample G j e hΔ hB x z t)
    (hP : Pair (Table.net G z) (radius z) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius z) t (ball p₀ b₀))
local notation "h₀" => mul_pos sample.record.sample.state.scale hP.target.positive

include hν hS hp hQ hn sample hP ha
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (radial scaling inversion heats unitRadial)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)
open Evolution (Supports row real imaginary)
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T) (f : Space G T V)
    (q : Reading (planeNet G.net (ball 0 1)) G.vacuum (inversion b) (scaling b) (heat f.clock))
    (P : Mode.Embedding s e j) (h : Joint Q)
    (hA : ∀ t, ∀ ht : t ∈ Ioc (0:ℝ) 1, Mode.Action e j ht
      (radial (inversion b) (scaling b) (heat f.clock) t))
    {X : ℝ → H} {R : Spacing} {r : ℝ}
    (hX : Observer.Family P (Echo.amplitude j G.vacuum
      (Window.innerForm (Table.net G z) G.vacuum (radius z) (Dyadic.step t) p₀ b₀ i o))
      (Level.orbit z • p₀) (mul_pos sample.record.sample.state.scale hP.target.positive) X)
    (a : Supports u v b R r)
local notation "Z₀" => row u v b a (X r)
local notation "Z₁" => real P u v b a (X r)
local notation "Z₂" => imaginary P u v b a (X r)
local notation "J₀" => inversion b
local notation "p₁" => heat f.clock
local notation "A₀" => radial (inversion b) (scaling b) (heat f.clock)
open Observer (trajectory Admissible Periodic)
open Twist (Moderate)
open Twist.Fan (factor)
open Stress.Insertion.Radial (Primary)
open Compare (Label Centered)
open Real (exp)
local notation "K₂" => generated (generators j c)
local notation "α₀" => trajectory (inversion b) (scaling b) (heat f.clock) (standard u v) X
variable (hα : ∀ d : ℝ, 0 < d → ∀ y ∈ generated (generators j c),
    unitRadial (inversion b) (scaling b) (heat f.clock) y = exp (-d) • y →
    Admissible (inversion b) (scaling b) (heat f.clock) (standard u v) y)
    (hp₁ : ∀ d : ℝ, 0 < d → ∀ y ∈ generated (generators j c),
      unitRadial (inversion b) (scaling b) (heat f.clock) y = exp (-d) • y →
      Moderate (trajectory (inversion b) (scaling b) (heat f.clock) (standard u v) X y) →
      Periodic (trajectory (inversion b) (scaling b) (heat f.clock) (standard u v) X y))
    (hw : ∀ (d : ℝ) (m : ℕ), 1 ≤ d-m →
      ∀ y : Primary (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ d,
        y.val ∈ Mode.core s c → ‖y‖ ≤ 1 → Label s m y →
        Twist.Log.Windows
          (trajectory (inversion b) (scaling b) (heat f.clock) (standard u v) X (P.map y.val))
          d (factor d m))
    (hT : Stabilizer.Spatial.Time.Real G j e)

include q h hA hX hα hp₁ hw
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical (Stage)
variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {K : Set H}
    {J C : Conjugation H} {p' : ℝ → H →L[ℂ] H}
    (stage : Stage M D K G.vacuum J C (scaling b) p')
    (hd : ∀ A, IsOpen A → M A = planeNet G.net A)

include hT stage hd

theorem compare (ρ : ℝ) (hρ : 1 < ρ) (y : E)
    (hy : Mode.Reads s e W₀ w₀ (mul_pos h₀ (zero_lt_one.trans hρ)) y) :
    ∃ (A : Component Q Δ) (l : Spacing), l.val + 1 ≤ ρ ∧
      ∀ v ∈ C₀, ⟪y,v⟫_ℝ = ⟪Port.column A 0 1 l ⟨ρ,zero_lt_one.trans hρ⟩,v⟫_ℝ := by
  refine column hν hS hp hQ hn sample hP ha u v b f q P h hA hX hα hp₁ hw hT ?_
    (Conserved.criterion_higher s h e hν hS hp hQ) ρ hρ y hy
  intro ho R r hr h' t _
  obtain ⟨_,_,g,_⟩ := sample.record.sample.frame
  have hs := sample.record.sample.state.scale
  have he := sample.kept
  unfold Table.net at he
  rw [Scalar.position hs,smul_zero] at he
  have hU := Pose.polar_one g (mul_pos hs (by norm_num : (0:ℝ)<6)) he
  exact Stabilizer.Centered.result hν hS hp hQ hn sample hP ha P h ho u v b stage hd hU hr
    (hX r hr) h' t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Measured
end
