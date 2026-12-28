module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cut

/-! Multiplication by a finite word preserves all spatial tails beyond its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {S T : Finset Site}

omit [Nonempty A] in
theorem cut_word (h : S ⊆ T) (x : ↥S → A) (y : ↥T → A) :
    cut S x ((Hilbert.tests q).word T y) =
      if project h y = x then (Hilbert.tests q).word T y else 0 := by
  rw [← cut_one T y,nested h]

theorem cut_average (hk : K.push q = q) (h : S ⊆ T) (x : ↥S → A) (y : ↥T → A)
    (f : Hilbert q) : (source hk).average T y (cut S x f) =
      if project h y = x then (source hk).average T y f else 0 := by
  change (entries q T y)⁻¹ * ⟪(Hilbert.tests q).word T y,cut S x f⟫ = _
  rw [← cut_inner,cut_word h]
  split
  · rfl
  rw [inner_zero_left,mul_zero]

theorem cut_localize (hk : K.push q = q) (h : S ⊆ T) (x : ↥S → A) (f : Hilbert q) :
    (source hk).localize T (cut S x f) = restrict q S x ((source hk).localize T f) := by
  simp only [Sample.localize_apply,Sample.projection,Tests.expand,map_sum,map_smul]
  refine sum_congr rfl fun y _ => ?_
  change _ = _ • cut S x ((Hilbert.tests q).word T y)
  rw [cut_average hk h,cut_word h]
  split
  · rfl
  rw [zero_smul,smul_zero]

theorem cut_slice (hk : K.push q = q) {n : ℕ} (h : S ⊆ cubes.box n) (x : ↥S → A)
    (f : Hilbert q) :
    (source hk).slice cubes (n+1) (cut S x f) =
      restrict q S x ((source hk).slice cubes (n+1) f) := by
  rw [Sample.slice,_root_.sub_apply,_root_.sub_apply,map_sub,
    cut_localize hk (h.trans (cubes.increase (Nat.le_succ n))),cut_localize hk h]

theorem cut_mem (S : Finset Site) (x : ↥S → A) (f : rapid hk) :
    cut S x f.val ∈ rapid hk := by
  obtain ⟨n,hn⟩ := cubes.cover S
  refine of_summable ?_ fun m => ?_
  · refine (((restrict q S x).continuous.tendsto _).comp f.property.1).congr' ?_
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (cut_localize hk (hn.trans (cubes.increase hj)) x f.val).symm
  refine (sum m f).summable.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop n] with j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt n.zero_le hj))
  have ha := hn.trans (cubes.increase (Nat.le_of_lt_succ hj))
  have hw := zero_le_one.trans (weight_one m (i+1))
  rw [Sample.amount,Sample.amount,cut_slice hk ha,Real.norm_of_nonneg
    (mul_nonneg hw (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (cut_le S x _) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
