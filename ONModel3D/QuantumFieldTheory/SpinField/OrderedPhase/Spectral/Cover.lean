module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Wave
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Compactness.Lindelof

/-! A countable family of compact real windows detects every frequency.
At each frequency the plane wave is nonzero, so it cannot vanish against
all smooth compactly supported real tests. Continuity of the transforms
then gives an open cover with a countable subcover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation Critical

theorem exists_compact_window_ne_zero (q : Point 2) :
    ∃ f : RealTest, HasCompactSupport (⇑f) ∧ windowTransform f q ≠ 0 := by
  by_contra! h
  have hz : ∀ᵐ x ∂volume, planeWave q x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (continuous_planeWave q).locallyIntegrable
    intro g hg hc
    have he := h (hc.toSchwartzMap hg) hc
    change (∫ x, planeWave q x * (g x : ℂ)) = 0 at he
    simpa only [Complex.real_smul,mul_comm] using he
  obtain ⟨x,hx⟩ := hz.exists
  exact one_ne_zero ((norm_planeWave q x).symm.trans (by rw [hx,norm_zero]))

theorem exists_window_cover :
    ∃ f : ℕ → RealTest, (∀ n, HasCompactSupport (⇑(f n))) ∧
      ∀ q : Point 2, ∃ n, windowTransform (f n) q ≠ 0 := by
  choose f hf hq using exists_compact_window_ne_zero
  let U (p : Point 2) := {q | windowTransform (f p) q ≠ 0}
  have ho (p) : IsOpen (U p) := isOpen_ne_fun (continuous_windowTransform (f p)) continuous_const
  have hc : Set.univ ⊆ ⋃ p, U p := fun q _ => Set.mem_iUnion.mpr ⟨q,hq q⟩
  obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover U ho hc
  exact ⟨f ∘ p,fun n => hf (p n),fun q => Set.mem_iUnion.mp (hp (Set.mem_univ q))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
