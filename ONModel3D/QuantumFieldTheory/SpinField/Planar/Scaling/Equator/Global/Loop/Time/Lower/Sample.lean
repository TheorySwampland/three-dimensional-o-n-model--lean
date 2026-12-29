module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Trial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common physical net and dyadic rail observations suffice for the late-time estimate. -/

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

universe w

/-- A sequence can choose its own physical net. On this single net the
interior probes and the pulse cuts use one ultrafilter for all labels. -/
def Samples (S : Finset Sweep.Site → ℝ) (α p M C h₀ : ℝ) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    (∀ i, smooth α (Solo.signal S (Solo.q p 1)) (t i) ≤ M) →
    ∃ (τ : ℕ → ℕ) (U : Ultrafilter ℕ) (H : Type w)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Ω : H) (N : Net H),
      (U : Filter ℕ) ≤ atTop ∧ Tendsto (t ∘ τ) U atTop ∧ ‖Ω‖ = 1 ∧
      PlanarLocal (planeNet N) ∧ Contact.Probes Ω (planeNet N) (t ∘ τ) U ∧
      ∀ᵐ s, ∀ z : ℝ, StripLimit S (t ∘ τ) U s z →
        ∀ n : ℕ, let h : ℝ := (1/2:ℝ)^n; ∀ hh : 0 < h,
          h ≤ h₀ → Trial.{w,w} Ω N α s z (C*exp (α*|s|)) h hh

theorem Samples.late {h₀ : ℝ} (h : Samples (entropy ν) α p M C h₀)
    (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64))
    (hc : 0 ≤ C) (hh : 0 < h₀) : Late (entropy ν) α p M := by
  apply of_schedules hν ha (lt_min hh (by norm_num : (0:ℝ) < 1/128))
    (show 0 ≤ 196608*C by positivity)
  intro t ht hm
  obtain ⟨τ,U,H,h₁,h₂,h₃,Ω,N,hU,ht',hΩ,hN,hp,hw⟩ := h t ht hm
  refine ⟨τ,U,?_⟩
  filter_upwards [hp.control hν hΩ hN hU ht',hw] with s hs hs'
  intro z hz x hx e he n r hr
  have hr' : 0 < r := by unfold r; positivity
  have hb := (hs' z hz n hr' (le_min_iff.mp hr).1).raw hν hs hx he
  rw [mul_assoc 196608 C]
  exact Word.step_of_raw ha ⟨hr',(le_min_iff.mp hr).2⟩ (by positivity) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
