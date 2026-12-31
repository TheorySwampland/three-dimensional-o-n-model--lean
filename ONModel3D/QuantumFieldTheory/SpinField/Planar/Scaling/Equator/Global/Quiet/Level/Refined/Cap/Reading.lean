module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Turn
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A single measurement on each mesh and its opposite side may be
compared with fluxes at the same cutoff. Only the errors need tend to
zero, with no uniform bound on the truncated density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric Filter Real
open Refined.Reading (Ordinary)
open Refined.Surface (Sample Sequence State one)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {E : Set ℂ} {κ a s r : ℝ} {step v : ℕ → ℝ}

def Accurate (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (step : ℕ → ℝ)
    (E : Set ℂ) (r : ℝ) : Prop :=
  ∃ v d : ℕ → ℝ, Sequence M x Ω κ step E v ∧
    Tendsto (fun n => v n - flux r (fun _ => d n)) atTop (𝓝 0) ∧
    Tendsto (fun n => other (M E) x Ω (v n) - flux (π-r) (fun _ => d n)) atTop (𝓝 0)

variable [TopologicalSpace.SeparableSpace H]
local notation "P" => placed (planeNet G.net) s

theorem Accurate.reads (h : State G x s) (he : Window κ E) (hb : Surface.Budget P x G.vacuum κ step E)
    (hv : Sequence P x G.vacuum κ step E v)
    (ha : Accurate P x G.vacuum κ step E r) :
    Tendsto (fun n => balance r (v n) (other (P E) x G.vacuum (v n))) atTop (𝓝 0) := by
  obtain ⟨u,d,hu,hi,ho⟩ := ha
  have h₁ := (converge h he hb hv).sub (converge h he hb hu)
  rw [sub_self] at h₁
  have h₂ := (transfer hi ho).add (h₁.const_mul (4*cos r))
  rw [mul_zero,add_zero] at h₂
  refine h₂.congr fun n => ?_
  rw [← shift,add_sub_cancel]
  congr 1
  unfold other
  ring

variable {F : ℝ → ℝ} {ξ : ℝ → H} {Δ T : ℝ}

theorem read (h : State G (ξ T) s) (hx : ‖ξ T‖ = 1) (he : Window κ E)
    (hb : Surface.Budget P (ξ T) G.vacuum κ step E)
    (hp : MirrorCap.Paired G ξ) (hr : r ∈ Ioo 0 π) (hc : cos r ≠ 0)
    (U : Motion H) (hU : U G.vacuum = G.vacuum) (hξ : U (ξ T) = ξ T)
    (hm : conjugate U (planeNet G.net (ball 0 (Corner.Shape.radius r))) = P E)
    (hy : excess G ξ F Δ T r = excess G ξ F Δ T (π-r))
    (ha : Accurate P (ξ T) G.vacuum κ step E r) :
    one P (ξ T) G.vacuum κ step E = capEnergy F Δ T r := by
  obtain ⟨u,_,hu,_⟩ := id ha
  exact identify_rotated hp hx hr hc U hU hξ hm hy (converge h he hb hu)
    (ha.reads h he hb hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
