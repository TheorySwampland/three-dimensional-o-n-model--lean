module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Selected

/-! Failure of strict decay on any growing interval would produce
a returning thermal sample whose charge-two reading is strictly
positive in its own unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open FirstZero.Orbit (unitReading)
open Return (SelectedAt BoxBound)

theorem noPlateau_of_selected_in {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (h : Meeting D) (hg : WindowGap D)
    (hs : ∀ ν S z μ Γ q, SelectedAt ν S z μ Γ q → BoxBound ν z Γ → unitReading μ 2 = 0) :
    NoPlateau := by
  by_contra hbad
  obtain ⟨_,_,_,_,_,_,ht,hb,hp⟩ := selected_of_not_noPlateau hD hc hd h hg hbad
  exact hp.ne' (hs _ _ _ _ _ _ ht hb)

theorem noPlateau_of_selected (hw : Wire.Input) (h : Meeting 1) (hg : WindowGap 1)
    (hs : ∀ ν S z μ Γ q, SelectedAt ν S z μ Γ q → BoxBound ν z Γ → unitReading μ 2 = 0) :
    NoPlateau := by
  obtain ⟨c,hc,hd⟩ := hw.density 1
  exact noPlateau_of_selected_in one_pos hc hd h hg hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
