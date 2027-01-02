module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Sample
import Mathlib.Tactic.Linarith

/-! Choose the auxiliary cuts strictly inside the prescribed larger disk while keeping the original complex amplitude. -/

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

include hν hS hp hQ hn rec₀ hP ha

theorem selected {q : ℝ} {k : Keeps Q Level.Even.Sign.antipode}
    (g : Scalar.Placement G j U d k) (hc : Cross.Full g.half)
    (f : Reservoir.Charts M₀ G.vacuum U K₀ q) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ F : H → ℝ, Priced (planeNet G.net (ball (s₀ • p₀) (s₀*b₀/r))) G.vacuum U K₀ F ∧
      ∀ a : Test Q c, Echo.amplitude j G.vacuum F a = W₀ a := by
  let : CompleteSpace K₀ := (show IsClosed (K₀ : Set H) from isClosed_closure).completeSpace_coe
  have m := rec₀.record.sample
  have hh : b₀ < b₀/r := (lt_div_iff₀ hr.1).mpr (mul_lt_of_lt_one_right hP.target.positive hr.2)
  obtain ⟨δ',⟨i',o',g'⟩,hδ'⟩ := ((m.pairs p₀ b₀ hP.target).and (Ioo_mem_nhdsGT
    (div_pos (sub_pos.mpr hh) (by norm_num : (0:ℝ) < 64)))).exists
  have hs := Rail.rings m.state.net m.state.circles m.slit m.state.scale
  have hd := (Read.Dyadic.detects m.state.net m.state.circles m.slit).placed m.state.scale
  have hh' := priced f hs hd m.state m.unit m.ordinary g' (zero_lt_one.trans m.step.1) ha
    (show o' < b₀/r by linarith only [hδ'.2,g'.right.2])
  rw [Scalar.position m.state.scale,← mul_div_assoc] at hh'
  refine ⟨_,hh',fun a => ?_⟩
  obtain ⟨u,v,z,hw,_,_⟩ := rec₀.record.disk hP.target ha
  rw [Echo.amplitude,Echo.amplitude,Echo.constant hν hS hp hQ hn hΔ g
    rec₀.record.supply rec₀.lower m.state m.slit f hc m.unit m.ordinary
    (zero_lt_one.trans m.step.1) ha (rec₀.kept u v) hw g' hP a,Table.net]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
