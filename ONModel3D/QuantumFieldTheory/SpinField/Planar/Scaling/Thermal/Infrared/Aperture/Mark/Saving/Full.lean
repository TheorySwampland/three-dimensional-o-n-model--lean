module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Prefix

/-! The forbidden plateau is a statement on rows for which the
rescaled mass tends to zero. It is therefore the same obstruction
for all fixed mass windows, including the window of width zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open Thermal.Length

theorem interval_of_tests (ht : Current.BoundedTwist) (hs : Tests) (D : ℝ) :
    ∃ η C : ℝ, Interval D η C := by
  obtain ⟨l,hl,K,R,hK,hR,h⟩ := Length.Remote.peaks ht
  obtain ⟨⟨hw⟩,_,hn,η,C,hη,hη',hC,hp⟩ := Length.data_of_prefix ht
    (h.ends (by omega)) hK.le hR (h.sources 1) hl
  obtain ⟨c,hc,hd⟩ := hw.density 1
  obtain ⟨F,hF,hr⟩ := (h.sources 1).roots hl
  have hx := no_flat ht hd hc hl hF.le hr hp hη hη' (zero_lt_one.trans_le hC) hs
  obtain ⟨d,hd',hdD⟩ := hw.density D
  obtain ⟨G,hG,hg⟩ := (h.sources D).roots hl
  obtain ⟨hm⟩ := hg.meeting ht hdD hd' hl hG.le
  obtain ⟨δ,U,hδ,hδ',hU,hu⟩ := hm.powers_of_noPlateau hd' hdD (hw.windowGap ht) hn
  obtain ⟨α,L,hα,hL,hb⟩ := Aperture.power hm hu hδ hδ' (zero_lt_one.trans_le hU) hdD hd' hx
  exact interval_of_strict hdD hd' hδ hδ' hU hu hα hL hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
