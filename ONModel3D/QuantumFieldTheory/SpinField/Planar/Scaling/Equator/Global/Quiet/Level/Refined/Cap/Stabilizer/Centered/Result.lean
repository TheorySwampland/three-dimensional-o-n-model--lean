module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Motion

/-! Both Ward rows for the actual selected sample are even under the internal half-turn and have no vacuum component at every time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Critical Critical.Interaction Filter Set Metric MeasureTheory
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test generated generators)
open Loop.Ratio (radius)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {x z : H} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c Δ t T₀ b₀ δ i o r : ℝ}
    {p₁ : ℝ × ℝ} {p₀ : ℂ} {d : Scalar.Law Q c Δ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T₀}
local notation "M₀" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => Loop.Ratio.radius p₁
local notation "K₀" => generated (generators j c)
local notation "W₀" => Echo.amplitude j G.vacuum
    (Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
    (Dyadic.step t) p₀ b₀ i o)
variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (rec₀ : Echo.Sample G j d hΔ hT x p₁ t)
    (hP : Pair (Table.net G p₁) (radius p₁) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius p₁) t (ball p₀ b₀))

open Thermal.Dose.Transport.Physical (Stage scaling)
open Rigid.Special.Axis.Dilation (Speed)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Selection.Letter.Packet.Field
open Ward.Evolution (Supports)
variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P₀ : Set H}
    {J C : Conjugation H} {p' : ℝ → H →L[ℂ] H} {R : Spacing} {T : Translation H}
    {s : Radial.System Q Δ}

include hν hS hp hQ hn rec₀ hP ha in
theorem result (P : Mode.Embedding s d j) (hj : Plane.Vertex.Joint Q)
    (ho : OrthogonalLaw (Rigid.normalizedLaw Q))
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T) (hs : Stage M D P₀ G.vacuum J C (scaling b) p')
    (hd : ∀ A, IsOpen A → M A = planeNet G.net A) (hk : Pose.UnitPolar G j c)
    (hr : r ∈ Ioo (0:ℝ) 1)
    (hx : Observer.Normal P W₀ (s₀ • p₀)
      (div_pos (mul_pos rec₀.record.sample.state.scale hP.target.positive) hr.1) z)
    (h : Supports u v b R r) :
    ∀ τ : ℝ, Ward.Compare.Centered s ho (Ward.Evolution.real P u v b h z τ) ∧
      Ward.Compare.Centered s ho (Ward.Evolution.imaginary P u v b h z τ) := by
  obtain ⟨U,k,g,hg,_,f⟩ := rec₀.record.sample.frame
  have h₀ := Arc.one hν hS hp hQ hn d hΔ
  have e := action_on P g hν hS hp hQ hj ho
  have hV := vacuum_map P g hg hk
  have a := (f _ rec₀.record.sample.state.scale).2
  obtain ⟨F,hF,hw⟩ := selected hν hS hp hQ hn rec₀ hP ha g hg a hr
  obtain ⟨hz,hz₀,hc⟩ := normal g hg hk h₀ u v e a.vacuum a.fixed hF hw hx
  have hm (ρ : ℝ) : conjugate U (planeNet G.net (ball 0 ρ)) = planeNet G.net (ball 0 ρ) := by
    have hh := (f 1 one_pos).2.motion (ball 0 ρ)
    rwa [Scalar.position one_pos,smul_zero,one_mul] at hh
  intro τ
  have hτ := even u v b hs hd a.fixed hm h hz hz₀ hc
  exact parts e hV (hτ τ) (hτ (-τ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
