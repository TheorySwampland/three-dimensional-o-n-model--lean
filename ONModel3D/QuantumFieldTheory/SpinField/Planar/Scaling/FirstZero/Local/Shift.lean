module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Shift.Support
import NonzeroQFT.HankelMirrorVolume

/-! A small translation preserves the integral of a nonnegative
increment. The change in supremum is controlled by the uniform
continuity of the fixed anchor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Filter QFTInfra.Foundation MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (integral_shiftProbe)
open scoped Topology

variable {D : Set (Point 2)} {A B : Source} {δ ε : ℝ}

private theorem integral_shift_increment {a : Point 2} (hb : SupportedIn D B)
    (hi : SupportedIn D (shift a (A+B) - A)) (i : Fin 2) :
    (∫ x, |(shift a (A+B) - A) i x|) = ∫ x, |B i x| := by
  simp_rw [abs_of_nonneg ((hi i).1 _), abs_of_nonneg ((hb i).1 _)]
  change (∫ x, shift a (A+B) i x - A i x) = _
  rw [integral_sub (shift a (A+B) i).integrable (A i).integrable, shift, integral_shiftProbe]
  change (∫ x, A i x + B i x) - (∫ x, A i x) = _
  rw [integral_add (A i).integrable (B i).integrable, add_sub_cancel_left]

private theorem sup_shift_increment (ha : SupportedIn D A) (B : Source)
    (hδ : 0 < δ) (i : Fin 2) :
    ∀ᶠ a : Point 2 in 𝓝 0, sSup (Set.range fun x => |(shift a (A+B) - A) i x|) ≤
      sSup (Set.range fun y => |B i y|) + δ := by
  have hu := (ha i).2.1.uniformContinuous_of_continuous (A i).continuous
  obtain ⟨r,hr,hs⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  filter_upwards [Metric.ball_mem_nhds (0 : Point 2) hr] with a ha'
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x,rfl⟩
  have hd : dist (x-a) x < r := by
    simpa only [dist_eq_norm, sub_right_comm x a x, sub_self, zero_sub, norm_neg, sub_zero]
      using Metric.mem_ball.mp ha'
  have ht := hs hd
  rw [Real.dist_eq] at ht
  change |A i (x-a) + B i (x-a) - A i x| ≤ _
  rw [add_comm (A i (x-a)), add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add (sup_bound (B i) (x-a)) ht.le)

theorem patch_shift (ho : IsOpen D) (ha : SupportedIn D A) (hb : B ∈ patch D A ε)
    (hpos : ∀ i, ∀ x ∈ tsupport ⇑(A i), A i x < B i x) :
    ∀ᶠ a : Point 2 in 𝓝 0, shift a B ∈ patch D A ε := by
  obtain ⟨C,hC,he,rfl⟩ := hb
  let δ := (ε - size C) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr he) (by norm_num)
  filter_upwards [shift_increment ho ha (ha.add hC) hpos,
    eventually_all.mpr (sup_shift_increment ha C hδ)] with a hi hs
  refine ⟨_, hi, ?_, (add_sub_cancel _ _).symm⟩
  have hu : size (shift a (A+C) - A) ≤ size C + 2 * δ := by
    simp only [size, Fin.sum_univ_two, integral_shift_increment hC hi]
    linarith only [hs 0, hs 1]
  exact hu.trans_lt (by unfold δ; linarith only [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
