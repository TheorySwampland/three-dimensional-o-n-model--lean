module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the physical reports on the band outside a hidden core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}

def Ring (ν : ProbabilityMeasure Ω) (δ c C : ℝ) :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {n N L : ℕ} {κ ε : ℝ} {P : Sensor A 0 L} {D : Finset Site}
    (h : Reported ν q P κ ε), ε ≤ δ → D ⊆ box (n/4) → 32 ≤ n → ∀ he : box n ⊆ box N,
    Barrier (table q h.entries_pos (box N)) (mask D) (n/2) he (C*exp (-(c*n)))

theorem ring (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), Ring ν δ c C := by
  obtain ⟨δ,C,c,hδ,hC,hc,hs⟩ := Exterior.barrier hν
  refine ⟨δ,hδ,c,hc,C,hC,?_⟩
  intro A _ _ _ q n N L κ ε P D h hε hD hn he
  rw [table_field h]
  exact hs (padding P D) he (by omega) (by omega)
    (small_channel hD hn (fun v hv => (h.small n (by omega) v hv).trans hε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
