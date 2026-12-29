module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Prefix.Power

/-! The second-harmonic exponent uses only the vanishing-mass
excursions, in addition to the ordinary cylinder bound. Both
radii in the conclusion belong to one row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open Thermal.Length.Remote (peaks)

theorem strict (ht : Current.BoundedTwist) (hs : Tests) :
    ∃ α L : ℝ, 0 < α ∧ 0 < L ∧ Strict 1 α L := by
  obtain ⟨l,hl,K,R,hK,hR,h⟩ := peaks ht
  obtain ⟨⟨hw⟩,⟨hm⟩,_,η,C,hη,hη',hC,hp⟩ := Length.data_of_prefix ht
    (h.ends (by omega)) hK.le hR (h.sources 1) hl
  obtain ⟨c,hc,hd⟩ := hw.density 1
  obtain ⟨F,hF,hr⟩ := (h.sources 1).roots hl
  have hi := zero_lt_one.trans_le hC
  exact Aperture.power hm hp hη hη' hi hd hc (no_flat ht hd hc hl hF.le hr hp hη hη' hi hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
