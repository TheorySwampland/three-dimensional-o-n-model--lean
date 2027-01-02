module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Result

/-! The initial magnetic disk row is fixed under both axial orthogonal
changes and total inversion. The physical sample supplies the time
reflection, including its action on the real exterior reading. -/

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

open Stress.Insertion.Radial (spatial spatial_inner)

theorem symmetric (h : Joint Q) (hT : Stabilizer.Spatial.Time.Real G j e)
    {R : ℝ} (hR : 1 < R) {a : E}
    (hu : Mode.Reads s e W₀ w₀ (mul_pos h₀ (zero_lt_one.trans hR)) a) :
    Column.Symmetric C₀ a := by
  have hm : Spin.Rotations C₀ := by
    rw [Conserved.Visibility.core s h e hν hS hp hQ]
    exact fun _ hB _ hv => Conserved.Visibility.spatial_mem s hB hv
  intro d v _ A hA he
  have hv : spatial K₁ Δ A a = a := by
    rcases he with h₁|rfl
    · exact Stabilizer.Spatial.observed hν hS hp hQ hn sample hP ha hu A hA h₁
    exact Stabilizer.Spatial.Time.central hν hS hp hQ hn sample hP ha hT hm
      (lt_mul_of_one_lt_right h₀ hR) hu
  have ht := spatial_inner s.geometry.conformal hA a v.val
  rwa [hv] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Measured
end
