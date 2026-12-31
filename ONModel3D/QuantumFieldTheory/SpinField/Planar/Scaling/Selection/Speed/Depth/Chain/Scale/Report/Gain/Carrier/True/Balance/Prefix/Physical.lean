module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Display
import Mathlib.Tactic.Positivity

/-! The full history over the physical right law gives the required simultaneous estimates for all active prefix masks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open MeasureTheory Reference UniqueCFT.Report NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped)
open Real (exp)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω}

theorem physical_stages (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
      {L m N k d s : ℕ} {P : Precision} {R : Sensor A 0 L}
      {q : Letters A} {κ δ : ℝ} (h : Reported ν q R κ δ)
      (K : Word A m → Law U), δ ≤ δ₀ → C*exp (-(c*s)) ≤ P.E^(2^d*k) →
      StageBand P (Tier.duo (grouped R m) K) δ (tape (blockTable q h.entries_pos m N) K) k d s := by
  obtain ⟨δ₀,C,c,hδ₀,hC,hc,hs⟩ := branch_barrier hν
  refine ⟨δ₀,hδ₀,c,hc,C,hC,?_⟩
  intro A U _ _ _ _ L m N k d s P R q κ δ h K hδ he
  rw [block_field h,← field_tape]
  intro M B _ _ _ _ _ _ _ _ T V α γ hα hγ hm S
  refine BarrierBand.of_exp hc hC.le he fun hn hl => ?_
  exact hs hα hγ (fun W n hn i hi => (hm W n hn i hi).trans hδ) S hn hl

theorem Display.frame {A X U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype X] [Fintype U] {p : Marginals X} {K : X → Law U} {b : U → A}
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x} {c C : ℝ}
    {N k d s l a w : ℕ} {P : Precision}
    (h : Display p K b hq c C) (hc : 0 < c) (hC : 0 ≤ C)
    (he : C*exp (-(c*s)) ≤ P.E^(2^d*k)) (hl : Layout P k d s l a w N) :
    FrameAt P (fun n => tape (p n) K) (b ∘ Prod.snd) hq k d s l a w N :=
  ⟨hl,fun {_ _ _} hw => (h.consistent hw).tape_crop K,h.send,
    BarrierBand.of_exp hc hC he (fun h₁ h₂ => (h.shield h₁ h₂).barrier)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
