module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Order
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Measurable

/-! Perturb all fields by a positive amount before comparing ratios.
Only the two endpoint partitions must stay positive in the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open Filter StatisticalMechanics PhaseDiagram Susceptibility.Average
open FixedCenter.Large.Plane (charge)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

private def addField (t : ℝ) : Rotor V E :=
  { R with
    f := fun x => R.f x + max t 0
    field := fun x => add_nonneg (R.field x) (le_max_right ..) }

private theorem read_limit (A : V → ℤ) :
    Tendsto (fun t => (addField R t).read (mark A)) (𝓝[>] 0) (𝓝 (R.read (mark A))) := by
  have ht : Continuous (fun t => (addField R t).rate) := by
    refine continuous_pi fun e => ?_
    cases e with
    | inl e => exact continuous_const
    | inr x => exact continuous_const.add (continuous_id.max continuous_const)
  have he : (addField R 0).rate = R.rate := by
    funext e
    cases e <;> simp [addField,Rotor.rate]
  have hu := (FixedCenter.Four.Word.continuous_fourier (charge R.u R.v) (mark A)).comp ht
  have hl := (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simp only [Function.comp_apply,he] at hl
  exact hl

variable [DecidableEq V]

theorem ordered (A B : V → ℤ) (h : B ≤ A) (i : V)
    (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    upper R A i ≤ upper R B i ∧ lower R B i ≤ lower R A i := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), upper (addField R t) A i ≤ upper (addField R t) B i ∧
      lower (addField R t) B i ≤ lower (addField R t) A i := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ratio _ (fun x => add_pos_of_nonneg_of_pos (R.field x)
      ((show 0 < t from ht).trans_le (le_max_left ..))) A B h i
  exact ⟨le_of_tendsto_of_tendsto
      ((read_limit R (A + unit i)).div (read_limit R A) hA.ne')
      ((read_limit R (B + unit i)).div (read_limit R B) hB.ne') (ht.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto
      ((read_limit R (B - unit i)).div (read_limit R B) hB.ne')
      ((read_limit R (A - unit i)).div (read_limit R A) hA.ne') (ht.mono fun _ h => h.2)⟩

theorem cross_read (A B : V → ℤ) (h : B ≤ A) (i : V) :
    R.read (mark (B - unit i)) * R.read (mark A) ≤
      R.read (mark (A - unit i)) * R.read (mark B) := by
  refine le_of_tendsto_of_tendsto ((read_limit R (B - unit i)).mul (read_limit R A))
    ((read_limit R (A - unit i)).mul (read_limit R B)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp (x : V) : 0 < (addField R t).f x :=
    add_pos_of_nonneg_of_pos (R.field x) ((show 0 < t from ht).trans_le (le_max_left ..))
  exact (div_le_div_iff₀ (read_pos _ hp B) (read_pos _ hp A)).mp (ratio _ hp A B h i).2

theorem cross_partition (A B : V → ℤ) (h : B ≤ A) (i : V) (q : V → ℝ) :
    unnormalized R (B - unit i) q * unnormalized R A q ≤
      unnormalized R (A - unit i) q * unnormalized R B q := by
  simp only [unnormalized_eq]
  rw [mul_mul_mul_comm _ _ (R.Z q),mul_mul_mul_comm _ _ (R.Z q) ((R.weaken q).read (mark B))]
  exact mul_le_mul_of_nonneg_left (cross_read _ A B h i) (mul_self_nonneg _)

private theorem split_positive (hf : ∀ x, 0 < R.f x) (A B : V → ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    R.read (mark (A+B)) ≤ R.read (mark A) * R.read (mark B) ∧
      R.read (mark A) * R.read (mark B) ≤ R.read (mark (A-B)) := by
  let a (P : V → ℤ) := R.read (mark (P+A)) / R.read (mark P)
  let b (P : V → ℤ) := R.read (mark (P-A)) / R.read (mark P)
  have hp := read_pos R hf
  have ht (P : V → ℤ) (x : V) : a (P + unit x) ≤ a P ∧ b P ≤ b (P + unit x) := by
    have hu := (ratio R hf (P+A) P (le_add_of_nonneg_right hA) x).1
    have hv := (ratio R hf P (P-A) (sub_le_self _ hA) x).1
    unfold upper at hu hv
    rw [div_le_div_iff₀ (hp _) (hp _)] at hu hv
    unfold a b
    rw [div_le_div_iff₀ (hp _) (hp _),div_le_div_iff₀ (hp _) (hp _),add_right_comm P (unit x) A,
      show P + unit x - A = P - A + unit x by abel]
    exact ⟨hu.trans_eq (mul_comm ..), (mul_comm ..).le.trans hv⟩
  have hv := order_of_step ht B 0 hB
  simp only [a,b,zero_add,zero_sub,read_zero,div_one,read_neg,
    show B-A = -(A-B) by abel,add_comm B A] at hv
  exact ⟨(div_le_iff₀ (hp B)).mp hv.1,(le_div_iff₀ (hp B)).mp hv.2⟩

/-- Opposite charges have at least their product weight. Equal signs
have at most that weight, also when some site fields vanish. -/
theorem charge_split (A B : V → ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    R.read (mark (A+B)) ≤ R.read (mark A) * R.read (mark B) ∧
      R.read (mark A) * R.read (mark B) ≤ R.read (mark (A-B)) := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (addField R t).read (mark (A+B)) ≤
        (addField R t).read (mark A) * (addField R t).read (mark B) ∧
      (addField R t).read (mark A) * (addField R t).read (mark B) ≤
        (addField R t).read (mark (A-B)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact split_positive _ (fun x => add_pos_of_nonneg_of_pos (R.field x)
      ((show 0 < t from ht).trans_le (le_max_left ..))) A B hA hB
  have hd := (read_limit R A).mul (read_limit R B)
  exact ⟨le_of_tendsto_of_tendsto (read_limit R (A+B)) hd (ht.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hd (read_limit R (A-B)) (ht.mono fun _ h => h.2)⟩

theorem branch_nonneg (i : V) (A B : V → ℤ) (h : B ≤ A)
    (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    0 ≤ 1 - loop R i A B - upper R A i * lower R B i := by
  obtain ⟨hu,hv⟩ := ordered R A B h i hA hB
  have hp : 0 ≤ upper R A i := div_nonneg (R.read_nonneg _) hA.le
  have hq : 0 ≤ lower R B i := div_nonneg (R.read_nonneg _) hB.le
  exact le_trans (div_nonneg (add_nonneg (mul_nonneg hp (sub_nonneg.mpr hv))
    (mul_nonneg hq (sub_nonneg.mpr hu))) zero_le_two) (branch R i A B hA hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
