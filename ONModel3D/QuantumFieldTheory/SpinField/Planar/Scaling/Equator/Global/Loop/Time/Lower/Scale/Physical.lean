module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Stage
import Mathlib.Tactic.Positivity

/-! Use the true spatial gain as the pulse cut on the normalized net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Algebra
open Window.Pulse.Rail

universe w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {G : ℝ → ℝ} {L h τ k : ℝ}

open Path
open NonGaussian (betaChi)
open Plane (entropy)
open Sweep
open Window.Pulse (LocalSteps)
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open scoped ENNReal
variable [TopologicalSpace.SeparableSpace H] {s α z A : ℝ}

/-- The local spatial data for one speed and one good radius.
The ledger is made directly from the vacuum rail family. -/
def AtStep (Ω : H) (N : Net H) (α z A : ℝ) (σ : Speed 1 h τ k) : Prop :=
  ∃ (v : Vacuum Ω) (d : RailSchedule N Ω 1) (G : ℝ → ℝ) (hq : Quote d v G)
    (u : Frames N Ω h τ k) (c : DiskSeam u 1) (V : RailMotion N Ω 1),
    (∀ j : ℤ, G (2*2^j) ≤ A * ((2*2^j)^α + (2*2^j)^(-α))) ∧
    (ledger d v hq).Line z ∧ (spatialGain Ω).Represents Ω ∧
    Gluing N 1 h τ k ∧ TubeDuality N σ ∧ Stages c V σ d v

theorem trial (hh : 0 < h) (hf : FiniteContact (units N s) Ω 1)
    (hs : ∀ ε : ℝ, ∀ hε : ε ∈ Ioo (0:ℝ) (1/8),
      AtStep Ω (units N s) α z A (speed hh hε.1 (Word.quarter hε))) :
    Trial.{w,w} Ω N α s z A h hh := by
  intro ε hε
  obtain ⟨v,d,G,hq,u,c,V,hu,hl,hr,hg,hd,hp⟩ := hs ε hε
  refine ⟨G,ledger d v hq,VonNeumannAlgebra H,(spatialGain Ω).cut,
    full (units N s) Ω 1 h (ε/4) (1-Window.Pulse.Rail.margin ε),hu,hl,c.cuts.realizes v,
    v.chain.cut_chain v.symmetric,
    hf.full_finite hp hr hg hd,?_,locality hq hf hp hr hg hd⟩
  intro m n hm hn
  exact (flat N Ω s h _ _ hh m n hm hn).le

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
