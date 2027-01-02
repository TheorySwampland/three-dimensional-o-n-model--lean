module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Measured.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Actual

/-! Turn the recovered modular row into the exact reading used by
the reciprocal disk comparison. The sample supplies both the
spatial covariance and the total inversion. -/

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

include q h hA hX in
theorem reading (hT : Stabilizer.Spatial.Time.Real G j e)
    (hr : r ∈ Ioo (0:ℝ) 1) (hR : 1 < R.val) (hi : 1/R.val ≤ r)
    (hc : Compare.Criterion s C₀ Z₁ Z₂)
    (y : E) (hy : Mode.Reads s e W₀ w₀ (mul_pos h₀ R.property) y) :
    ∃ (A : Component Q Δ) (l : Spacing), l.val + 1 ≤ R.val ∧
      ∀ v ∈ C₀, ⟪y,v⟫_ℝ = ⟪Port.column A 0 1 l R,v⟫_ℝ := by
  obtain ⟨_,_,g,_⟩ := sample.record.sample.frame
  have hx := origin hν hS hp hQ hn sample hP ha u v b f q P h hA hX a hr hR hi
  have he : y = Z₁ 0 := by
    rw [Evolution.real_zero]
    exact hy.unique hx.real
  have hs : Column.Symmetric C₀ (Z₁ 0) := by
    rw [← he]
    exact symmetric hν hS hp hQ hn sample hP ha h hT hR hy
  have hf : Frame.Fixed e W₀ w₀ R₀ :=
    fun z {_} hv => Stabilizer.physical hν hS hp hQ hn sample hP ha z hv
  let l : Spacing := ⟨R.val-1,sub_pos.mpr hR⟩
  have hl : l.val + 1 ≤ R.val := (sub_add_cancel R.val 1).le
  obtain ⟨A,_,_,hrow⟩ := Evolution.recover (hD := h₀) (R := R) (h := a) (x := X r) P u v b f g q hR.le ⟨hr.1,hr.2.le⟩
    (hA _ _) h hν hS hp hQ hx hf hl hs hc
  refine ⟨A,l,hl,fun z _ => ?_⟩
  rw [he,(hrow 0 Compare.zero_mem).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Measured
end
