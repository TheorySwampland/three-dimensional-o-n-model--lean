module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Measured
import Mathlib.Tactic.Linarith

/-! The pair of target fluxes is recovered from a common weighted identity on compact sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar


open Critical Filter MeasureTheory Real Set Metric
open Planar.Recovery.Plane (space)
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Dyadic (step)
open Refined.Surface (State)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (innerForm outerForm)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : ℕ → H} {x : H} {ξ : ℝ → H}
    {K : Submodule ℂ H} {z : ℝ × ℝ} {t : ℝ}

def Weighted (G : Ground H) (X : ℕ → H) (z : ℝ × ℝ) (t : ℝ) :=
  ∀ (c : ℂ) (b ρ : ℝ), ρ ∈ Icc (2/5:ℝ) (11/5) → cos ρ ≠ 0 → Polar.Placed z c b ρ →
    Target (Table.net G z) (radius z) c b → Select.Aligned (radius z) t (ball c b) →
    ∃ δ i o, Pair (Table.net G z) (radius z) c b δ i o ∧
      Tendsto (fun n => balance ρ
        (innerForm (Table.net G z) G.vacuum (radius z) (step t) c b i o (X n))
        (outerForm (Table.net G z) G.vacuum (radius z) (step t) c b i o (X n))) atTop (𝓝 0)

theorem charge [TopologicalSpace.SeparableSpace H]
    (m : State G x (Level.orbit z)) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (ho : Reading.Ordinary (Table.net G z) x G.vacuum (radius z))
    (h : Passage.SphereLimit G X x) (ht : 0 < t)
    (hd : Passage.Uniform (Table.net G z) G.vacuum X)
    (hw : Dyadic.Decay (Table.net G z) x G.vacuum) (he : Weighted G X z t) :
    Polar.Charge G x z t := by
  intro c b ρ hρ hc hp g ha
  obtain ⟨δ,i,o,j,hj⟩ := he c b ρ hρ hc hp g ha
  have h₀ : ρ ∈ Ioo (0:ℝ) π := ⟨by linarith only [hρ.1],by linarith only [hρ.2,pi_gt_three]⟩
  obtain ⟨d,h₁,h₂⟩ := Passage.transfer m hr hΩ hx ho h ht j ha hd hw h₀ hj
  exact ⟨δ,i,o,d,j,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
end
