module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Weight
public import UniqueCFT.Lattice.Report.Law

/-! A finite readout of the joint height and Gaussian observations.
The private reconstruction within a cell uses the centered Gaussian
reference law and the original height distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize

open MeasureTheory StatisticalMechanics.FixedCenter.Five
open Channel (Decoder)
open UniqueCFT.Report (Law)

structure Partition (W I : Type) [MeasurableSpace W] [Fintype I]
    {E : Type} [MeasurableSpace E] (π : Measure E) where
  word : E × (I → ℝ) → W
  measurable : Measurable word
  positive : ∀ w, 0 < π.prod volume (word ⁻¹' {w})

namespace Partition

variable {W E I : Type} [Fintype I] [MeasurableSpace W]
    [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    (P : Partition W I π) {F : E → I → ℝ}
local notation "Y" => (I → ℝ)

def mass (F : E → I → ℝ) (w : W) := ∫ p in P.word ⁻¹' {w}, weight F p ∂π.prod volume

theorem mass_pos (hF : Measurable F) (w : W) : 0 < P.mass F w := by
  rw [mass,integral_pos_iff_support_of_nonneg (fun p => (Quantize.positive F p).le)
    (integrable_weight π hF).integrableOn,
    show Function.support (weight F) = Set.univ from
      Set.eq_univ_of_forall fun p => (Quantize.positive F p).ne',Measure.restrict_apply_univ]
  exact P.positive w

variable [Fintype W] [MeasurableSingletonClass W]

def decoder : Decoder W (E × Y) (π.prod volume) :=
  Decoder.normalized P.word P.measurable (weight (fun _ => 0))
    (integrable_weight π measurable_const)
    (.of_forall fun p => Quantize.positive _ p) (P.mass_pos measurable_const)

def law (hF : Measurable F) : Law W where
  mass := P.mass F
  positive := P.mass_pos hF
  total := (P.decoder.sum_bin (integrable_weight π hF)).trans (total π hF)

theorem reconstruction (hF : Measurable F) (p : E × Y) :
    P.decoder.fill (P.decoder.bin (weight F)) p =
      P.decoder.weight p * (P.law hF).mass (P.word p) := rfl


end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize
end
