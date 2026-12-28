module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Parameter

/-! A uniform one-root estimate on the large records of one
temperature gives the ordinary estimate at all radii of that row.
The large-volume limit comes after the two scales are chosen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter
open NonGaussian (betaChi)
open Newton.Contact (Roots)

variable {D K R : ℝ} {L : ℕ}

theorem Source.Tests.cost (h : Source.Tests D K R L) (hL : 4 ≤ L) :
    ∃ B > (0:ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ j : ℕ,
      (2:ℝ)^j * m β ≤ D → ∀ᶠ N in atTop, Packing.Cost (in_band hb) B N L j :=
  Packing.high (A := K) (R := R) hL fun β hb i hw hp hq =>
    (h β hb i hw hp hq).mono fun _ ht =>
      Packing.of_field (in_band hb) (ht.single (in_band hb))

theorem Source.Tests.roots (h : Source.Tests D K R L) (hL : 4 ≤ L) :
    ∃ B > (0:ℝ), Roots D B L := by
  obtain ⟨B,hB,hu⟩ := h.cost hL
  exact ⟨pointDecayConstant*B,mul_pos pointDecayConstant_pos hB,
    fun β hb i hw => (hu β hb i hw).mono fun _ hn => hn.root hB.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
