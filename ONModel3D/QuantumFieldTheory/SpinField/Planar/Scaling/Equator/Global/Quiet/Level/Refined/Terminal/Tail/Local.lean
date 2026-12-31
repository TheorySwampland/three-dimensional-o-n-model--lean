module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Uniform
import Mathlib.Tactic.Linarith

/-! The limiting local cost is superlinear in the radius, uniformly over the entire latitude patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real MeasureTheory
open Refined.Surface (State Sample)
open Refined.Cell (envelope)
open Refined.Reading (Ordinary)
open Refined.Dyadic (step)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W : Set ℂ} {κ a b s C R γ t D B h : ℝ}
    {n j k : ℕ} {p : ℂ}

local notation "P" => placed (planeNet G.net) s

open Loop (patch)
open Loop.Ratio (radius)

def Local (G : Ground H) (x : H) (n : ℕ) (C B γ R : ℝ) :=
  ∀ z ∈ patch, Ready G x (orbit z) (radius z) →
    ∀ h p, Window C h R p (radius z) → ∀ F E, Rim n C h F → Rim n C h E →
      F ⊆ E → E ⊆ envelope (radius z) → E \ F ⊆ closedBall p (R/20) →
      |residual (Table.net G z) x G.vacuum (radius z) (ball p R) F E
        (read G x (orbit z) (radius z) F) (read G x (orbit z) (radius z) E)| ≤ B*R^γ*R

theorem local_bound [TopologicalSpace.SeparableSpace H] (g : Uniform G x)
    (n : ℕ) (hC : 1 ≤ C) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ R in 𝓝[>] (0:ℝ), Local G x n C B γ R := by
  obtain ⟨B,γ,hB,hg,h⟩ := g (n+38) (C+12) (by linarith only [hC])
  refine ⟨upper n B γ,γ,upper_pos n hB hg,hg,?_⟩
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have h₀ : Tendsto (fun r : ℝ => ((n:ℝ)+2+(n+2))*(C+12+2)*64*r^2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds
      : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).pow 2).const_mul
        (((n:ℝ)+2+(n+2))*(C+12+2)*64)
  filter_upwards [h₀.eventually_lt_const (by norm_num : (0:ℝ) < 1/100),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with R hR hr z hz m h p w F E d e he hw hd
  exact estimate m w hB hg d e he hw hd (fun a ha => hh ⟨ha.1,ha.2.trans_lt hr⟩ z hz) hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
