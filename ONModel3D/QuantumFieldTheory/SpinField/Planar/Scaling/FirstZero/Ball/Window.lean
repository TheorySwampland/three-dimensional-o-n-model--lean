module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Window.Inside

/-! On the fixed ball the Kelvin weight has a uniform positive upper
bound. The volume of the same ball controls the integral part of the
size of every transformed source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision QFTInfra.Foundation MeasureTheory

variable {h r δ : ℝ} {T : RealTest →ₗ[ℝ] RealTest}

private theorem weight_bound (hs : Shape h r) (δ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ axialBall h r, radius x ^ (2 * δ - 6) ≤ K := by
  have hp : 0 < h - r := sub_pos.mpr hs.away
  have hc : ContinuousOn (fun t : ℝ => t ^ (2 * δ - 6)) (Set.Icc (h-r) (h+r)) :=
    continuousOn_id.rpow_const fun _ ht => Or.inl (hp.trans_le ht.1).ne'
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr ((sub_le_self h hs.pos.le).trans (le_add_of_nonneg_right hs.pos.le))) hc
  exact ⟨u ^ (2 * δ - 6), Real.rpow_pos_of_pos (hp.trans_le hu.1) _,
    fun _ hx => hmax ⟨(hs.bounds hx).1.le, (hs.bounds hx).2.le⟩⟩

private theorem bound_window (hs : Shape h r) {f : RealTest}
    (hf : Local.Inside (axialBall h r) f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    (∫ x, |f x|) + sSup (Set.range fun x => |f x|) ≤
      (volume.real (axialBall h r) + 1) * M := by
  have he : ∀ x ∉ axialBall h r, |f x| = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hf.2 x) hx), abs_zero]
  rw [add_mul, one_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine add_le_add ?_ (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hb x))
  calc
    _ ≤ ∫ _ in axialBall h r, M := integral_mono f.integrable.abs.integrableOn
      (integrableOn_const hs.bounded.measure_lt_top.ne) hb
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

theorem Acts.size_le (ht : Acts δ T) (hs : Shape h r) :
    ∃ C : ℝ, 0 < C ∧ ∀ A, SupportedIn (axialBall h r) A → size (T ∘ A) ≤ C * size A := by
  obtain ⟨K, hk, hK⟩ := weight_bound hs δ
  have hp : 0 < (volume.real (axialBall h r) + 1) * K :=
    mul_pos (add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one) hk
  refine ⟨_, hp, fun A ha => ?_⟩
  rw [size, size, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hf := ht.inside hs (ha.inside i)
  refine le_trans (bound_window hs hf (M := K * sSup (Set.range fun x => |A i x|)) ?_) ?_
  · intro x
    by_cases hx : x ∈ axialBall h r
    · rw [ht _ (hs.good (ha.inside i)), abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ radius x from Real.sqrt_nonneg _) _)]
      exact mul_le_mul (hK x hx) (sup_bound (A i) _) (abs_nonneg _) hk.le
    · rw [image_eq_zero_of_notMem_tsupport (mt (@hf.2 x) hx), abs_zero]
      exact mul_nonneg hk.le ((abs_nonneg _).trans (sup_bound (A i) x))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
