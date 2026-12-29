module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Rail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial gluing and synchronized changes imply both finite replacement identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Algebra
open Window.Pulse.Rail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {G : ℝ → ℝ} {L h τ k : ℝ}

open Path
open NonGaussian (betaChi)
open Plane (entropy)
open Sweep
open Window.Pulse (LocalSteps)
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open scoped ENNReal

theorem flat (N : Net H) (Ω : H) (s h τ k : ℝ) (hh : 0 < h)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (full (units N s) Ω 1 h τ k (flats m) (flats n)).toReal =
      netContact Ω (planeNet N) (exp s) (4*h*m*exp s) (4*h*n*exp s) := by
  rw [← Scale.contact N Ω _ (show 0 < 4*h*m by positivity)
      (show 0 < 4*h*n by positivity),
    netContact_eq _ _ _ (by positivity) (by positivity), cutContact_zero,
    full,pathArm_flats,pathArm_flats,mul_right_comm 4 (m:ℝ) h,mul_right_comm 4 (n:ℝ) h]
  rfl

variable [TopologicalSpace.SeparableSpace H] {u : Frames N Ω h τ k}
    {c : DiskSeam u 1} {V : RailMotion N Ω 1}
    {σ : Speed 1 h τ k} {d : RailSchedule N Ω 1} {v : Vacuum Ω}

theorem locality (hq : Quote d v G) (hf : FiniteContact N Ω 1)
    (hp : Stages c V σ d v) (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N 1 h τ k) (hd : TubeDuality N σ) :
    LocalSteps (net (fun p q => (full N Ω 1 h τ k p q).toReal)
      ((ledger d v hq).correction σ)) := by
  rw [signed d v hq σ]
  have he := hf.full_finite hp hr hg hd
  have hs : Synchronized c V σ d v := hf.synchronized hp hr hg hd
  have ho : Path.Openings (spatialGain Ω) (fun p q => (full N Ω 1 h τ k p q).toReal)
      (d.scale v σ).signed :=
    Insertions.openings (hs.insertions hr hg he hd) c.cuts v he
  have hl : Path.Local (net (fun p q => (full N Ω 1 h τ k p q).toReal)
      (d.scale v σ).signed) :=
    Path.Openings.local ho v.chain v.dual
      (v.chain.mergeLaw v.symmetric (c.cuts.realizes v) he)
  refine ⟨hl endpoint_period,?_⟩
  intro w
  apply hl
  have h := same_pair w
  rw [endpoint_pulses,endpoint_pulses,h.length,h.charge,h.area]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
