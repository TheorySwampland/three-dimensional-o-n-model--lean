module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Monotone
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Local
import NonzeroQFT.AngularVolume

/-! Strict negativity on one component propagates to all nonzero
nonnegative windows on the same limit. Only the witness needs separated
supports. The four windows in the conclusion may even coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {S : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- A single nonzero separated reading rules out equality on any positive
quartet. Indeed equality would persist under restricting the four supports,
giving an open set of zeros of the analytic connected kernel. -/
theorem negative_of_separated (hl : IsSpinLimit ν F a μ S W) (i : Fin 2)
    (hn : ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i 1) f ≤ 0)
    (hg : ∃ g : Fin 4 → RealTest, (∀ j, HasCompactSupport ⇑(g j)) ∧
      (Pairwise fun j k => Disjoint (tsupport ⇑(g j)) (tsupport ⇑(g k))) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) g ≠ 0) :
    ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i 1) f < 0 := by
  intro f hf
  refine lt_of_le_of_ne (hn f hf) fun hz => ?_
  let U (j : Fin 4) := {x | 0 < f j x}
  have hu (j) : IsOpen (U j) := isOpen_lt continuous_const (f j).continuous
  have hne (j) : (U j).Nonempty := by
    by_contra h
    apply (hf j).1
    exact SchwartzMap.ext fun x =>
      le_antisymm (le_of_not_gt fun hpos => h ⟨x, hpos⟩) ((hf j).2 x)
  obtain ⟨K, ha, he⟩ := exists_fourth_density hl.moments hl.os hl.wick hl.wightman i
  have hzero : ∀ x, Function.Injective x → K x = 0 := by
    apply zero_of_open_products ha hu hne
    intro u hu' hc hs hd
    rw [← he u hc hd, zero_of_subwindow hl.moments i hn hf hz u hu' hc hs, Complex.ofReal_zero]
  obtain ⟨g, hc, hd, hnonzero⟩ := hg
  apply hnonzero
  apply Complex.ofReal_injective
  rw [he g hc hd, Complex.ofReal_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_injective_config 4] with x hx
  exact mul_eq_zero_of_left (hzero x hx) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
