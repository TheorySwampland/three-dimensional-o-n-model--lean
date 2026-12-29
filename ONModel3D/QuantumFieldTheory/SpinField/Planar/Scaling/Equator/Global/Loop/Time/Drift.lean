module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Transport
import Mathlib.Tactic.Linarith

/-! From the moving-radius estimate to angular transport on the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift

open Filter Real Set
open scoped Topology
open MeasureTheory StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q mask cap)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

/-- The same threshold and summable error give the moving-angle law
and the full fixed-angle observation budget. The only input from the
continuum here is one lower estimate at a bounded straight signal. -/
theorem transport (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ p₀ M : ℝ, p₀ ∈ Ioc (0:ℝ) (1/384) ∧ 0 ≤ M ∧
      ∀ p ∈ Ioc (0:ℝ) p₀, Lower.Late (entropy ν) α p M →
      ∀ z : ℝ, exp z ≤ 1/32 →
      ∃ (T : ℕ → ℝ) (C γ : ℝ), Monotone T ∧ 0 ≤ C ∧ γ ∈ Ioc (0:ℝ) (7/50) ∧
        Window.Angle (potential (entropy ν) α p) z (1/128) T (Window.lossRate C γ) ∧
        Quiet.Budget (Window.table (potential (entropy ν) α p) z)
          (fun k => reading (entropy ν) α p k (Window.aperture z k)) T (Window.lossRate C γ) 1 := by
  obtain ⟨p₀,M,hs,hm,h⟩ := adjust hν ha ha'
  refine ⟨p₀,M,hs,hm,?_⟩
  intro p hp hl z hz
  have hz' := exp_le_one_iff.mp (hz.trans (by norm_num))
  obtain ⟨T,C,γ,ht,hC,hγ,hd⟩ := h p hp hl z hz'
  exact ⟨T,C,γ,ht,hC,hγ,hd.angle hν ha hp.1 hz ht,hd.budget hν ha hp.1 hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift
end
