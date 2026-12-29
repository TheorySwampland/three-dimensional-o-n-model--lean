module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Tail

/-! Pass the finite conditional estimate through the layer sum to every rapid test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

/-- A single conditional projection pays a cubic spatial loss, uniformly
in the size of the input cylinder and the number of output layers. -/
theorem table_bound (e : Estimates hk) (i : Site) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) (N : ℕ),
      let f := (Hilbert.tests q).expand (cubes.box n) a
      ∑ j ∈ range N, (source hk).amount cubes (stageWeight m) (condition q i f) j ≤
        C * (stageWeight (3*(m+1)) n * ‖f‖) := by
  obtain ⟨H,r,D,hr,hu,hD,he⟩ := tail e i
  have hd := zero_le_one.trans hD
  refine ⟨cost H r D m, cost_nonneg hr hd _ _, ?_⟩
  intro n a N f
  let Z := ∑' j, stageWeight (m+1) j * r^j
  have ht := Meet.Reading.Orbit.weighted
    (d := fun j => ‖(source hk).slice cubes j (condition q i f)‖)
    (N := cutoff H n) hr hu (mul_nonneg hd (norm_nonneg f))
    (fun j => (slice_norm hk j _).trans ((condition_le i f).trans
      (le_mul_of_one_le_left (norm_nonneg f) hD)))
    (he n a) m N
  have hz : Z ≤ Z * stageWeight (3*(m+1)) n :=
    le_mul_of_one_le_right (sum_nonneg hr m) (weight_one _ _)
  refine ht.trans ((mul_le_mul_of_nonneg_right (add_le_add (radius H n m) hz)
    (mul_nonneg hd (norm_nonneg f))).trans_eq ?_)
  rw [← add_mul,mul_assoc,mul_left_comm _ D,← mul_assoc]
  rfl

theorem condition_bound (e : Estimates hk) (i : Site) (m : ℕ) :
    ∃ C : ℝ, ∀ (f : rapid hk) (N : ℕ),
      ∑ j ∈ range N, (source hk).amount cubes (stageWeight m) (condition q i f.val) j ≤
        C * ‖pack hk (3*(m+1)) f‖ := by
  obtain ⟨C,hC,h⟩ := table_bound e i m
  refine ⟨C,fun f N => ?_⟩
  let T := condition q i
  let u := fun n => (source hk).localize (cubes.box n) f.val
  have ht : Tendsto (fun n => ∑ j ∈ range N, (source hk).amount cubes (stageWeight m)
      (T (u n)) j) atTop
      (𝓝 (∑ j ∈ range N, (source hk).amount cubes (stageWeight m) (T f.val) j)) :=
    tendsto_finsetSum _ fun j _ =>
      ((((source hk).slice cubes j).continuous.tendsto _).comp
        ((T.continuous.tendsto _).comp f.property.1)).norm.const_mul (stageWeight m j)
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hb := (sum (3*(m+1)) f).summable.sum_le_tsum (range (n+1)) (fun j _ =>
    mul_nonneg (zero_le_one.trans (weight_one _ _)) (norm_nonneg _))
  replace hb := hb.trans_eq (sum (3*(m+1)) f).tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hC)
  unfold u
  rw [← Sample.sum_slice,map_sum,Finset.mul_sum]
  refine le_trans (b := ∑ k ∈ range (n+1), ∑ j ∈ range N,
    (source hk).amount cubes (stageWeight m) (T ((source hk).slice cubes k f.val)) j) ?_
      (sum_le_sum fun k _ => ?_)
  · simp only [Sample.amount,map_sum]
    rw [Finset.sum_comm]
    apply sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (zero_le_one.trans (weight_one _ _))
  obtain ⟨a,ha⟩ := (source hk).slice_expand cubes k f.val
  rw [ha]
  exact h k a N

theorem condition_mem (e : Estimates hk) (i : Site) (f : rapid hk) :
    condition q i f.val ∈ rapid hk := by
  refine of_summable (condition_converge hk i f.val) fun m => ?_
  obtain ⟨C,h⟩ := condition_bound e i m
  exact summable_of_sum_range_le (fun j =>
    mul_nonneg (zero_le_one.trans (weight_one m j)) (norm_nonneg _)) (h f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
