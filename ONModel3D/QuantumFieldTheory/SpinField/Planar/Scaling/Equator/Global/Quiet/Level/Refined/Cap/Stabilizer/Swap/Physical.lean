module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Vector

/-! The physical inversion in the center circle interchanges the two forms on every compact magnetic test and on its vacuum response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter MeasureTheory Real Critical Critical.Interaction
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Ratio (radius)
open Fast (vector)
open Scalar (Test)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {c Δ t T b₀ δ i o : ℝ} {p₁ : ℝ × ℝ} {p₀ : ℂ}
    {d : Scalar.Law Q c Δ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}

local notation "W" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => radius p₁

variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x p₁ t)

open Loop.Time
variable {τ : ℕ → ℝ} {V : Filter Light.Index}
    (q : Lower.Source G τ V) (hd : Cell.Dilates G)
    (hP : Pair (Table.net G p₁) (radius p₁) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius p₁) t (ball p₀ b₀))

local notation "F₀" => Window.innerForm W G.vacuum κ (Dyadic.step t) p₀ b₀ i o
local notation "F₁" => Window.outerForm W G.vacuum κ (Dyadic.step t) p₀ b₀ i o
local notation "w₀" => s₀ • p₀

include hν hS hp hQ hn r q hd hP ha in
theorem exchange (a : Test Q c) :
    F₁ (vector j (a.circle d w₀ (mul_pos r.record.sample.state.scale hP.target.positive))) = F₀ (vector j a) ∧
    Echo.amplitude j G.vacuum F₁ (a.circle d w₀ (mul_pos r.record.sample.state.scale hP.target.positive)) = Echo.amplitude j G.vacuum F₀ a := by
  apply covariance hν hS hp hQ hn r w₀ (mul_pos r.record.sample.state.scale hP.target.positive) a
  intro U hU y hy hy'
  exact Swap.change q hd hy.scene hy'.scene hU hP r.record.sample.step ha

include hν hS hp hQ hn r hP in
theorem sides : Echo.amplitude j G.vacuum F₀ (c := c) = Echo.amplitude j G.vacuum F₁ := by
  have m := r.record.sample
  obtain ⟨U,k,g,_,_,f⟩ := m.frame
  exact Echo.opposite hν hS hp hQ hn hΔ g r.record.supply m.state m.slit
    (f _ m.state.scale).2.vacuum r.mirror hP (Dyadic.step t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
