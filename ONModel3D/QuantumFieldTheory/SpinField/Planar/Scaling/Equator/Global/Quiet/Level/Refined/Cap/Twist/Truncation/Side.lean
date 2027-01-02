module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Representation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A full-space vector represents each finite response. The corrected vector represents the actual limiting form on the magnetic sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Surface (State)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω y : H} {f : H → ℝ}
    {s κ δ i o : ℝ} {c : ℂ}

local notation "W" => placed (planeNet G.net) s

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open Cap.Reservoir (Charts)
open scoped InnerProductSpace

variable {K : Submodule ℂ H} {U : Motion H} {q₀ ε : ℝ}

local notation "E₀" => ball c b
local notation "T₀" => Window.ring c i o
local notation "B₁" => W (ball c (b/radius L))

variable {B : VonNeumannAlgebra H} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {F₀ F₁ : H → ℝ}

structure Side (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H)
    (F₀ F₁ : H → ℝ) (P ε : ℝ) (z y : H) (Y : ℕ → Row.self B) : Prop where
  bound : ‖z‖ ≤ 162*P*Projection.budget 31
  small : ‖y‖ ≤ ε
  reads : Signal.Represents u v K F₁ (z+y) Y
  response : ∀ A : Row.self B.commutant, (Cap.Local.response F₀ Ω (A.val Ω) : ℂ) =
    ⟪z,Row.opposite u v A⟫_ℂ

theorem side (hΩ : ‖Ω‖ = 1) (h : Fast.Test B Ω F₀ P 31) (hp : 0 ≤ P)
    (he : Signal.Estimate u v U K (fun x => F₁ x - F₀ x) ε) (hc : 0 ≤ ε) :
    ∃ z y Y, Side u v K F₀ F₁ P (ε*‖Scalar.center Ω U‖) z y Y := by
  obtain ⟨z,y,Y,hz,hy,hr,hw⟩ := Accuracy.compensated hΩ h hp he hc
  exact ⟨z,y,Y,hz,hy,hr,hw⟩

structure Accurate (G : Ground H) (y : H) (s κ t : ℝ) (c : ℂ) (b : ℝ) (j : ℕ)
    (L i o : ℝ) (f : H → ℝ) (P : ℝ) (K : Submodule ℂ H) (ε : ℝ) : Prop where
  data : Data G y s κ t c b j L i o f P
  front : ∃ z w Y, Side data.large data.largeDual K
    (J (placed (planeNet G.net) s) G.vacuum c b i o f)
    (Window.innerForm (placed (planeNet G.net) s) G.vacuum κ (step t) c b i o) P ε z w Y
  rear : ∃ z w Y, Side data.smallDual data.rearDual K
    (F (placed (planeNet G.net) s) G.vacuum c b i o f)
    (Window.outerForm (placed (planeNet G.net) s) G.vacuum κ (step t) c b i o) P ε z w Y

theorem corrected (h : Data G y s κ t c b j L i o f P) (hΩ : ‖G.vacuum‖ = 1)
    (hp : 0 ≤ P) (he : Estimates h U K ε) (hc : 0 ≤ ε) :
    Accurate G y s κ t c b j L i o f P K (ε*‖Scalar.center G.vacuum U‖) := by
  refine ⟨h,side (U := U) hΩ h.frontTest hp ?_ hc,side (U := U) hΩ h.rearTest hp ?_ hc⟩
  · intro β _ x z r hr hx hz
    simpa only [Window.innerForm,Window.form,J,Window.front,add_sub_add_left_eq_sub]
      using he.1 r hr hx hz
  intro β _ x z r hr hx hz
  simpa only [Window.outerForm,Window.form,F,Window.rear,add_sub_add_left_eq_sub]
    using he.2 r hr hx hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
