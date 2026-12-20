module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Plus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Four
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ScalarFluctuation

/-! The scalar truncated correlation only depends on the spin pair and
the length of the magnetization, scalar-variance/finite.md, lines 97–104. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open QFTModel.ONModel3D.StatisticalMechanics.Ising (siteProbe norm_coordinate)

theorem truncated_formula {ν : State} (ht : IsTranslationInvariant ν) (x : Site) :
    OrderedPhase.truncated ν x = readings ν (pair x 0) - readings ν (siteProbe 0) ^ 2 := by
  have hx (σ : Spins) : siteProbe 0 (shift x σ) = siteProbe x σ := by
    change (σ (x + 0)).val 0 = (σ x).val 0
    rw [add_zero]
  rw [OrderedPhase.truncated,lagCovariance,pair_comm x 0]
  simp_rw [hx]
  change readings ν (pair 0 x) - readings ν (siteProbe 0) * readings ν (siteProbe x) = _
  rw [stationary_siteProbe ht x,stationary_siteProbe ht 0,sq]

theorem truncated_eq_norm {ν : State} (ht : IsTranslationInvariant ν) (x : Site) :
    OrderedPhase.truncated ν x = spinTwoPoint ν x - ‖magnetization ν‖ ^ 2 := by
  rw [truncated_formula ht,pair_comm x 0,pair_read ht,sub_zero,
    stationary_siteProbe ht 0,norm_coordinate,sq_abs]

theorem truncated_eq_plus {β : ℝ} (hb : 0 ≤ β) {ν : State} (ht : IsTranslationInvariant ν)
    (hl : ‖magnetization ν‖ = spontaneousMagnetization 1 β)
    (hp : ∀ x, spinTwoPoint ν x = spinTwoPoint (plus β) x) :
    OrderedPhase.truncated ν = OrderedPhase.truncated (plus β) := by
  funext x
  rw [truncated_eq_norm ht,truncated_eq_norm (plus_stationary hb),hl,plus_length hb,hp x]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
