module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Slide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At strong fields the initial true circle is continued outside
the measurement disk. A second frame centered on that circle
makes the same radial slit estimate available at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Wing.Collar (Room Width)
open Strong.Hinge (Priced)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}
    {a R l l₀ δ d ε C t T : ℝ}

local notation "𝓜" => planeNet G.net

def Interior (X : H) (M : Set ℂ → VonNeumannAlgebra H) (R C : ℝ) :=
  ∀ e : ℝ, e^2 = 1 → ∃ (f : Frame) (a b c : ℝ), f.hand = e ∧ -(3/4:ℝ) ≤ f.base 0 ∧
    (a,b) ∈ sample ∧ gain X M f R a b c ≤ ENNReal.ofReal C

theorem deep [TopologicalSpace.SeparableSpace H] (s : Setting G ξ T C)
    (hp : Priced (ξ T) 𝓜 l₀ δ C) (hs : Size l₀ δ t l) (hw : Width l d δ)
    (hε : ε ∈ Icc (0:ℝ) l) (he : Strong.Estimates (ξ T) 𝓜 48 d ε)
    (hR : R ∈ Ioc (0:ℝ) (1/10^81)) (hl : l ≤ R/1000) :
    Interior (ξ T) 𝓜 R (allowance C l) := by
  have hu : R ∈ Ioc (0:ℝ) (1/10^80) := ⟨hR.1,by linarith only [hR.2]⟩
  have hv : l ∈ Ioc (0:ℝ) (R/4) := ⟨hs.small.1,by linarith only [hl,hR.1]⟩
  have w : Room (2*R) l d :=
    ⟨⟨by linarith only [hR.1],by linarith only [hR.2]⟩,
      ⟨hs.small.1,by linarith only [hl,hR.1]⟩,hw.pos,hw.narrow⟩
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  obtain ⟨⟨a,b⟩,hab,v,β,hv',hβ,hg,hc⟩ := draw_gate hs s.pos hp hw hε
  have ha : -8 ≤ a := by
    have hh : -5 ≤ a := hab.1.1
    linarith only [hh]
  intro e h₁
  obtain ⟨f,hf,h⟩ := facing (sample_inside hab).1 hu e h₁
  have hi := (component (f.base-north) 0).trans h.north_near
  change |f.base 0-1| ≤ _ at hi
  refine ⟨f,a,b,a,hf,by linarith only [(abs_le.mp hi).1],hab,?_⟩
  refine (gain_bound s hab hu hv h.north_near h.upright a hv').trans
    (le_trans (add_le_add ?_ le_rfl) hc)
  exact w.gate (p := (a,a)) h.point h.normal ⟨h.order,h.order⟩ q s.vacuum s.rotations s.circles hε.1
    he hβ hg hg (h.gate w ha (sample_inside hab).2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
