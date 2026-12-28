module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Space

/-! Pass the two-weight posterior estimate to all tests by finite truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def truncate (n : ℕ) (f : rapid hk) : core hk :=
  ⟨(source hk).localize (cubes.box n) f.val,by
    rw [Sample.localize_apply,Sample.projection]
    exact expand_mem hk _ _⟩

theorem truncate_le (m n : ℕ) (h : Spatial hk (stageWeight m)) (f : rapid hk) :
    ‖h.encode (truncate n f)‖ ≤ ‖pack hk m f‖ := by
  rw [h.norm_encode,← (h.sum _).tsum_eq,← (sum _ _).tsum_eq]
  refine (h.sum (truncate n f)).summable.tsum_le_tsum (fun j => ?_) (sum m f).summable
  simp only [Sample.amount,truncate,Sample.slice_localize]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (weight_one m j))
  split
  · exact le_rfl
  rw [map_zero,norm_zero]
  exact norm_nonneg _

theorem centered_tendsto (t : ℕ) (f : rapid hk) :
    Tendsto (fun n => centered hk t (truncate n f).val) atTop (𝓝 (centered hk t f.val)) := by
  have ht : Tendsto (fun n => (truncate n f).val) atTop (𝓝 f.val) := f.property.1
  exact (((step hk ^ t).continuous.tendsto _).comp ht).sub
    ((((source hk).law.continuous.tendsto _).comp ht).smul_const _)

theorem finite (e : Estimates hk) (f : rapid hk) (t m N : ℕ) :
    ∑ j ∈ range N, (source hk).amount cubes (stageWeight m) (centered hk t f.val) j ≤
      e.r^t * (cost e.H e.s e.C m * ‖pack hk (input m) f‖) := by
  let h := e.spatial (input m)
  let k := e.spatial m
  have ht : Tendsto (fun n => ∑ j ∈ range N, (source hk).amount cubes (stageWeight m)
      (centered hk t (truncate n f).val) j) atTop
      (𝓝 (∑ j ∈ range N, (source hk).amount cubes (stageWeight m) (centered hk t f.val) j)) :=
    tendsto_finsetSum _ fun j _ =>
      ((((source hk).slice cubes j).continuous.tendsto _).comp
        (centered_tendsto t f)).norm.const_mul (stageWeight m j)
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let g := h.encode (truncate n f)
  have hh := k.layer.finite (h.movement k t g) N
  rw [k.amount,h.movement_embed,h.embed_encode] at hh
  refine hh.trans (le_trans ((e.prediction m).decay g t) ?_)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (truncate_le (input m) n h f)
      (cost_nonneg e.space_pos e.nonneg e.H m)) (pow_nonneg e.time_pos.le t)

theorem step_mem (e : Estimates hk) (f : rapid hk) : step hk f.val ∈ rapid hk := by
  have hm : centered hk 1 f.val ∈ rapid hk := by
    apply of_summable
    · simp only [centered,pow_one,map_sub,map_smul,projection,localize_one]
      exact (Reverse.convergence (source hk) hk _).sub tendsto_const_nhds
    intro m
    exact summable_of_sum_range_le (fun j =>
      mul_nonneg (zero_le_one.trans (weight_one m j)) (norm_nonneg _)) (finite e f 1 m)
  have hh := (rapid hk).add_mem hm ((rapid hk).smul_mem ((source hk).law f.val)
    (core_le e (one_mem hk)))
  rwa [centered,pow_one,sub_add_cancel] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
