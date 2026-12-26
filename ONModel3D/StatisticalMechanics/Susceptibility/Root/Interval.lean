module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.Root.Scalar
import ONModel3D.StatisticalMechanics.Susceptibility.Width.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Riccati.Lower

/-! On a fixed positive temperature interval, the two bounds on the sum
of square roots yield the half-power bound for the radial stiffness. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Root

theorem interval {N : ℕ+} (hN : 3 ≤ N.val) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ β ∈ Set.Icc b B ∩ divergenceSet N, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      c * h ^ (1/2 : ℝ) ≤ Moment.load β i j h := by
  obtain ⟨C,hC,hu⟩ := Width.upper hN hij hb hB
  refine ⟨(1 / (4*C)) ^ (3/2 : ℝ), by positivity, ?_⟩
  rintro β ⟨hβ,hd⟩ h hh
  have hl := Riccati.lower hN hij hik hjk hd hh.1
  exact scalar hC hh.1 (Moment.radial_nonneg (by omega) hij hd.1 hh.1)
    (hl.trans (mul_le_mul_of_nonneg_left (hu β hβ h hh) hh.1.le))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Root
