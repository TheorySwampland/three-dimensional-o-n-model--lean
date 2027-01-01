module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Trial.Source

/-! A candidate is compared to the measured charge on the exterior tests of one enclosing disk. The candidate can depend on the target disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Trial

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open Scalar (Test generated generators)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open Cap.Window (innerForm outerForm)
open Refined.Dyadic (step)
open Loop.Ratio (radius)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {G : Ground H}
    {c Δ T t : ℝ} {d : Scalar.Law Q c Δ} {z : ℝ × ℝ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T} {x : H}
    {w : ℂ} {b δ i o ρ : ℝ}
local notation "W" => Table.net G z
local notation "X" => Collar.sequence j d hΔ hT
local notation "F" => innerForm W G.vacuum (radius z) (step t) w b i o
local notation "J" => outerForm W G.vacuum (radius z) (step t) w b i o

def Compared (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 1 ≤ T) (z : ℝ × ℝ) (t : ℝ)
    (w : ℂ) (b ρ i o : ℝ) : Prop :=
  ∃ D : Test Q c → ℝ, Regular d D ∧ Fits G j d hΔ hT z w b ρ D ∧
    ∃ (p : ℂ) (R : ℝ), ∀ a : Test Q c, Away p R a →
      innerForm (Table.net G z) G.vacuum (radius z) (step t) w b i o (Fast.vector j a) = D a

theorem charge [TopologicalSpace.SeparableSpace H]
    [(generated (generators j c)).HasOrthogonalProjection]
    (r : Echo.Sample G j d hΔ hT x z t)
    (h : ∀ (w : ℂ) (b ρ : ℝ), ρ ∈ Icc (2/5:ℝ) (11/5) → cos ρ ≠ 0 →
      Polar.Placed z w b ρ → Target W (radius z) w b → Select.Aligned (radius z) t (ball w b) →
      ∀ δ i o, Pair W (radius z) w b δ i o → Compared G j d hΔ hT z t w b ρ i o) :
    Polar.Charge G x z t := by
  apply r.record.sample.charge
  intro w b ρ hρ hc hp ht ha
  obtain ⟨δ,i,o,hP⟩ := (r.record.sample.pairs w b ht).exists
  obtain ⟨D,hd,hf,p,R,he⟩ := h w b ρ hρ hc hp ht ha δ i o hP
  unfold Fits at hf
  refine ⟨δ,i,o,hP,hf.congr fun n => ?_⟩
  obtain ⟨h₁,h₂⟩ := on_cut r hP ha hd he n
  rw [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Trial
end
