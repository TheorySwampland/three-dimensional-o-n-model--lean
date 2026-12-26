module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Interior.Support
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! For nonnegative increments the integral is unchanged. To control
the supremum, pull the argument back to the original compact support,
so that every nearby dilation is tested on the same compact set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Filter QFTInfra.Foundation MeasureTheory
open scoped Topology

theorem integral_rescale (r : Spacing) (A : Source) (i : Fin 2) :
    (∫ x, rescale r A i x) = ∫ x, A i x := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp_rw [rescale_apply]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (A i) r.val
    (hR := r.property.le), hd, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ r.property.ne'), one_mul]

variable {D : Set (Point 2)} {A B : Source} {δ ε : ℝ}

private theorem integral_increment {r : Spacing} (hb : SupportedIn D B)
    (hi : SupportedIn D (rescale r (A+B) - A)) (i : Fin 2) :
    (∫ x, |(rescale r (A+B) - A) i x|) = ∫ x, |B i x| := by
  simp_rw [abs_of_nonneg ((hi i).1 _), abs_of_nonneg ((hb i).1 _)]
  change (∫ x, rescale r (A+B) i x - A i x) = _
  rw [integral_sub (rescale r (A+B) i).integrable (A i).integrable, integral_rescale]
  change (∫ x, A i x + B i x) - (∫ x, A i x) = _
  rw [integral_add (A i).integrable (B i).integrable, add_sub_cancel_left]

private theorem sup_increment (ha : SupportedIn D A) (hb : SupportedIn D B)
    (hδ : 0 < δ) (i : Fin 2) :
    ∀ᶠ r in 𝓝 (⟨1, zero_lt_one⟩ : Spacing), SupportedIn D (rescale r (A+B) - A) →
      sSup (Set.range fun x => |(rescale r (A+B) - A) i x|) ≤
        sSup (Set.range fun y => |B i y|) + δ := by
  have hs : ∀ᶠ r in 𝓝 (⟨1, zero_lt_one⟩ : Spacing),
      ∀ y ∈ tsupport ⇑((A+B) i), r.val ^ 3 * (A+B) i y - A i (r.val⁻¹ • y) <
        sSup (Set.range fun x => |B i x|) + δ := by
    refine ((ha.add hb) i).2.1.isCompact.eventually_forall_of_forall_eventually fun y _ => ?_
    have ht : Continuous (fun z : Spacing × Point 2 =>
        z.1.val ^ 3 * (A+B) i z.2 - A i (z.1.val⁻¹ • z.2)) :=
      (((continuous_subtypeVal.comp continuous_fst).pow 3).mul
        (((A+B) i).continuous.comp continuous_snd)).sub ((A i).continuous.comp continuous_inverse_point)
    refine (ht.tendsto _).eventually_lt_const ?_
    change (1 : ℝ) ^ 3 * (A i y + B i y) - A i ((1 : ℝ)⁻¹ • y) < _
    rw [one_pow, one_mul, inv_one, one_smul, add_sub_cancel_left]
    exact ((le_abs_self _).trans (sup_bound (B i) y)).trans_lt (lt_add_of_pos_right _ hδ)
  filter_upwards [hs] with r hr hi
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [abs_of_nonneg ((hi i).1 x)]
  change r.val ^ 3 * (A+B) i (r.val • x) - A i x ≤ _
  by_cases hx : r.val • x ∈ tsupport ⇑((A+B) i)
  · simpa only [inv_smul_smul₀ r.property.ne'] using (hr (r.val • x) hx).le
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  exact (sub_nonpos.mpr ((ha i).1 x)).trans
    (add_nonneg ((abs_nonneg _).trans (sup_bound (B i) x)) hδ.le)

theorem size_increment_lt (ha : SupportedIn D A) (hb : SupportedIn D B) (he : size B < ε) :
    ∀ᶠ r in 𝓝 (⟨1, zero_lt_one⟩ : Spacing),
      SupportedIn D (rescale r (A+B) - A) → size (rescale r (A+B) - A) < ε := by
  let δ := (ε - size B) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr he) (by norm_num)
  filter_upwards [eventually_all.mpr (sup_increment ha hb hδ)] with r hr hi
  have hu : size (rescale r (A+B) - A) ≤ size B + 2 * δ := by
    simp only [size, Fin.sum_univ_two, integral_increment hb hi]
    linarith only [hr 0 hi, hr 1 hi]
  exact hu.trans_lt (by unfold δ; linarith only [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
