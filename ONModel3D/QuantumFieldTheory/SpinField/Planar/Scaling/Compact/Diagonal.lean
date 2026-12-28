module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition
import NonzeroQFT.AngularVolume

/-! Product volume ignores coincidences even when the first insertion is
integrated as a separate variable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

theorem ae_injective_cons (n : ℕ) :
    ∀ᵐ p : Point 2 × Config 2 n, Function.Injective (Fin.cons p.1 p.2) := by
  have hm := (volume_preserving_piFinSuccAbove (n := n) (fun _ => Point 2) 0).symm
  filter_upwards [hm.quasiMeasurePreserving.ae (ae_injective_config (n + 1))] with p hp
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero'] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
