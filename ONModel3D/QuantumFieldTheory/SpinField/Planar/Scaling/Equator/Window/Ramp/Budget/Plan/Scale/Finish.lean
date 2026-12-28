module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Next
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! Each step selects a block using its expected incremental cost.
The selection never depends on a position or a stopping time. This
implements the averaging argument for the complete magnetic table
without adjoining an extra random permutation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Finset StatisticalMechanics MeasureTheory Scale
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)

include p

theorem suffix {S T : Finset ↥(t.B U)} (hst : Disjoint S T) :
    t.readPrice U F (S ∪ T) ≤ t.readPrice U F S + (T.card:ℝ) * E +
      512000 * A * ∑ i ∈ Icc 1 T.card, (i:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨b,hb,hcost⟩ := p.choose hst ht
    have hd : Disjoint (insert b S) (T.erase b) :=
      disjoint_insert_left.mpr ⟨notMem_erase _ _,hst.mono_right (erase_subset _ _)⟩
    have hu : insert b S ∪ T.erase b = S ∪ T := by
      ext x
      by_cases he : x = b
      · simp [he,hb]
      · simp [he]
    have hi := ih _ (erase_ssubset hb) hd
    rw [hu] at hi
    rw [← card_erase_add_one hb,sum_Icc_succ_top (by omega : 1 ≤ (T.erase b).card + 1)]
    rw [← card_erase_add_one hb] at hcost
    push_cast at hcost ⊢
    linarith only [hi,hcost]

theorem completed {c : Site} (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) :
    (∫ ω, ∫ z, F (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure) ≤
      F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) := by
  have hh := p.suffix (S := ∅) (T := univ) (by simp)
  have he : t.readPrice U F ∅ = F ∅ := by simp [readPrice,record]
  rw [empty_union,he,card_univ,Fintype.card_coe] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (t.resolution.permutation t.stop t.ratio (t.block_cube hu hn))
    (mul_nonneg (by norm_num) p.constant)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice
