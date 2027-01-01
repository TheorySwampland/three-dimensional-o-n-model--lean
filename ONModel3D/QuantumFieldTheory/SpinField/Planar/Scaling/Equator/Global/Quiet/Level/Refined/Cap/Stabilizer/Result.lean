module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.All

/-! Spatial inversions preserving the target disk leave both the measured form and its vacuum response unchanged on every compact positive test. -/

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

local notation "F₀" => Window.innerForm W G.vacuum κ (Dyadic.step t) p₀ b₀ i o

variable (hP : Pair (Table.net G p₁) (radius p₁) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius p₁) t (ball p₀ b₀)) {v : ℝ}

include hν hS hp hQ hn r hP ha

theorem orthogonal (z : ℂ) (hv : 0 < v)
    (he : v^2+(s₀*b₀)^2 = ‖z-s₀ • p₀‖^2) (a : Test Q c) :
    F₀ (vector j (a.circle d z hv)) = F₀ (vector j a) ∧
    Echo.amplitude j G.vacuum F₀ (a.circle d z hv) = Echo.amplitude j G.vacuum F₀ a := by
  apply Prod.mk.inj
  exact Triple.all_radius (L := s₀*10^5) (d := d) (b := s₀*b₀) (w := s₀ • p₀)
    (fun a => (F₀ (vector j a),Echo.amplitude j G.vacuum F₀ a))
    (fun p {_} ht hl he b => Prod.ext
      (large hν hS hp hQ hn r hP ha p ht hl he b).1
      (large hν hS hp hQ hn r hP ha p ht hl he b).2) z hv he a

theorem diagonal (z : ℂ) (hv : 0 < v)
    (he : v^2+(s₀*b₀)^2 = ‖z-s₀ • p₀‖^2) (a : Test Q c) :
    F₀ (vector j (a.circle d z hv)) = F₀ (vector j a) :=
  (orthogonal hν hS hp hQ hn r hP ha z hv he a).1

theorem physical (z : ℂ) (hv : 0 < v)
    (he : v^2+(s₀*b₀)^2 = ‖z-s₀ • p₀‖^2) (a : Test Q c) :
    Echo.amplitude j G.vacuum F₀ (a.circle d z hv) = Echo.amplitude j G.vacuum F₀ a :=
  (orthogonal hν hS hp hQ hn r hP ha z hv he a).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
