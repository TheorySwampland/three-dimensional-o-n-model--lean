module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ChordGraph
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Equator

/-! Opposite nonnegative charge sources under a zero-field O(N) torus
law. Both the source and its quadratic bound use that same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram Needle

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]

theorem torus_pair_bound (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T) :
    HasPairBound (torusLaw N β π) i j := by
  cases subsingleton_or_nontrivial (Transverse i j) with
  | inl _ => exact torus_pair_bound_subsingleton h hβ π
  | inr _ =>
    apply torus_pair_bound_of_gap
    intro p q hp hq d h₁ h₂
    have hP := continuous_source i j p
    have hQ := continuous_source i j q
    have hw := continuous_torusWeight N β π
    obtain ⟨c,w,he,hp'⟩ := localize_spin h ((continuous_expGap hP hQ d).mul hw)
      ((continuous_pairGap hP hQ d).mul hw) h₁ h₂
    apply (chordGraph hβ π c).no_gap w (attenuate_nonneg c hp) (attenuate_nonneg c hq) d
    · apply remove_offset h hβ π c w
      simpa only [Pi.mul_apply,expGap,source_alongSpin] using he
    · apply remove_offset h hβ π c w
      simpa only [Pi.mul_apply,pairGap,source_alongSpin] using hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
