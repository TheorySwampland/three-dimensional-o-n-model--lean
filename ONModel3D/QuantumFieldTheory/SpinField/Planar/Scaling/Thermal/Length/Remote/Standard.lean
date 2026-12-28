module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Successful
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Final
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Pair

/-! A single cylinder bound suffices for the two susceptibility powers
throughout the temperature band. All label tests refer to the same
geometry, chosen before the charge exponent and the history constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

theorem peaks (ht : Current.BoundedTwist) :
    ∃ l : ℕ, 4 ≤ l ∧ ∃ K R : ℝ, 0 < K ∧ 0 ≤ R ∧ Peaks K R l := by
  obtain ⟨D,hD,hcov⟩ := cover ht
  obtain ⟨l₀,hl₀,h⟩ := Current.Twist.Row.Label.Production.pair_label ht
  let l := max (D+3) l₀
  have hl : D+3 ≤ l := le_max_left ..
  have hl' : l₀ ≤ l := le_max_right ..
  refine ⟨l,hl₀.trans hl',peaks_of_pairs ht hcov hD hl
    (fun _ hC => regular hcov hD hl (zero_le_one.trans hC)) ?_⟩
  intro ρ hρ hr F hF
  obtain ⟨L₀,_,hL⟩ := h ρ hρ hr F hF
  refine ⟨L₀,fun ξ hξ => ?_⟩
  obtain ⟨ε,hε,H,hH,hp⟩ := hL ξ hξ
  exact ⟨ε,hε,H,hH,hp l hl'⟩

theorem growth (ht : Current.BoundedTwist) :
    ∃ η > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), Reheat.Growth η c C := by
  obtain ⟨l,hl,K,R,hK,hR,h⟩ := peaks ht
  exact h.growth ht hl hK.le hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
