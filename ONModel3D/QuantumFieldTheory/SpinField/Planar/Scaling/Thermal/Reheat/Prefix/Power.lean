module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.NoPlateau
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Prefix

/-! The two estimates on record radii determine the entire physical
length window. The returning law is selected and tested on its own
temperature path before the strict exponents are used for reheating. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

variable {J M U R : ℝ} {L W : ℕ}

theorem Return.Powers.growth {η C : ℝ} (h : Return.Powers 1 η C) :
    Reheat.Growth η C⁻¹ C := by
  intro β hb r t hr hrt hm
  obtain ⟨hl, hu, _⟩ := h β hb r t hr hrt hm
  have hp := positive (in_band hb) r
  exact ⟨(le_div_iff₀ hp).mp hl, (div_le_iff₀ hp).mp hu⟩

theorem data_of_prefix (hB : Current.BoundedTwist)
    (hw : Weak.PeakTests J M W) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hr : Source.Tests 1 U R L) (hL : 4 ≤ L) :
    Nonempty Wire.Input ∧ Nonempty (Meeting 1) ∧ NoPlateau ∧
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 1 ≤ C ∧ Return.Powers 1 η C := by
  obtain ⟨hi⟩ := hw.input hJ hM hB
  obtain ⟨c, hc, hden⟩ := hi.density 1
  obtain ⟨F, hF, hroot⟩ := hr.roots hL
  obtain ⟨hm⟩ := hroot.meeting hB hden hc hL hF.le
  have hg : WindowGap 1 := hi.windowGap hB
  have hn := hm.noPlateau one_pos hc hden hg
  exact ⟨⟨hi⟩, ⟨hm⟩, hn, hm.powers_of_noPlateau hc hden hg hn⟩

theorem growth_of_prefix (hB : Current.BoundedTwist)
    (hw : Weak.PeakTests J M W) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hr : Source.Tests 1 U R L) (hL : 4 ≤ L) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C := by
  obtain ⟨_, _, _, η, C, hη, _, hC, hg⟩ := data_of_prefix hB hw hJ hM hr hL
  have hp := zero_lt_one.trans_le hC
  exact ⟨η, hη, C⁻¹, inv_pos.mpr hp, C, hp, hg.growth⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
