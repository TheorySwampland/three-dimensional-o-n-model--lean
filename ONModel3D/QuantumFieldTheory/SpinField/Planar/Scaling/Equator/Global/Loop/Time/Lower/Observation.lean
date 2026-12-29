module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sample
import Mathlib.Tactic.Positivity

/-! Conditional smoothing from the spatial net and its measured rail observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p M C : ℝ}

open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Window.Pulse.Rail (speed)
open Scale

universe w

/-- At each shift, both the net and the geometry are read in units of
the same physical radius. All orders of the nested limits are explicit. -/
def Observations (S : Finset Sweep.Site → ℝ) (α p M C h₀ : ℝ) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    (∀ i, smooth α (Solo.signal S (Solo.q p 1)) (t i) ≤ M) →
    ∃ (τ : ℕ → ℕ) (U : Ultrafilter ℕ) (H : Type w)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (Ω : H) (N : Net H),
      (U : Filter ℕ) ≤ atTop ∧ Tendsto (t ∘ τ) U atTop ∧ ‖Ω‖ = 1 ∧
      PlanarLocal (planeNet N) ∧ Contact.Probes Ω (planeNet N) (t ∘ τ) U ∧
      ∀ᵐ s, StraightNet Ω (planeNet (units N s)) 1 ∧
        ∀ z : ℝ, StripLimit S (t ∘ τ) U s z →
        ∀ n : ℕ, let h : ℝ := (1/2:ℝ)^n; ∀ hh : 0 < h, h ≤ h₀ →
          ∀ ε : ℝ, ∀ hε : ε ∈ Ioo (0:ℝ) (1/8),
            AtStep Ω (units N s) α z (C*exp (α*|s|)) (speed hh hε.1 (Word.quarter hε))

theorem Observations.samples {h₀ : ℝ} (ho : Observations.{w} (entropy ν) α p M C h₀)
    (hν : IsFreeBoundaryState betaChi ν) : Samples.{w} (entropy ν) α p M C h₀ := by
  intro t ht hm
  obtain ⟨τ,U,H,h₁,h₂,h₃,h₄,Ω,N,hU,ht',hΩ,hN,hp,hw⟩ := ho t ht hm
  refine ⟨τ,U,H,h₁,h₂,h₃,Ω,N,hU,ht',hΩ,hN,hp,?_⟩
  filter_upwards [hp.regular hΩ hN ht',hw] with s hs hs'
  intro z hz n r hh hr
  exact Scale.trial hh (Scale.finite hp hν hΩ hN hU ht' hs hs'.1)
    (hs'.2 z hz n hh hr)

theorem Observations.late {h₀ : ℝ} (ho : Observations (entropy ν) α p M C h₀)
    (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64))
    (hc : 0 ≤ C) (hh : 0 < h₀) : Late (entropy ν) α p M :=
  (ho.samples hν).late hν ha hc hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
