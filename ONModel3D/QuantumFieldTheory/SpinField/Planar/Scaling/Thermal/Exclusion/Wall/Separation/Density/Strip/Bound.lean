module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Energy

/-! Eventual even-moment bounds and vanishing for a family of measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω}
    {X Y : ι → Ω → ℝ}

structure Bounded (l : Filter ι) (μ : ι → Measure Ω) (X : ι → Ω → ℝ) : Prop where
  all : ∀ i, All (μ i) (X i)
  bound : ∀ n, ∃ C : ℝ, ∀ᶠ i in l, energy (μ i) (X i) n ≤ C

structure Vanishes (l : Filter ι) (μ : ι → Measure Ω) (X : ι → Ω → ℝ) : Prop where
  all : ∀ i, All (μ i) (X i)
  limit : ∀ n > 0, Tendsto (fun i => energy (μ i) (X i) n) l (𝓝 0)

theorem Bounded.one (hm : ∀ i, IsFiniteMeasure (μ i))
    (hb : ∃ C : ℝ, ∀ᶠ i in l, (μ i Set.univ).toReal ≤ C) :
    Bounded l μ (fun _ => 1) := by
  refine ⟨fun i => ?_, fun n => ?_⟩
  · let _ := hm i
    exact ⟨measurable_const, fun n => by simpa only [Pi.one_apply,one_pow] using
      (integrable_const (1:ℝ) : Integrable _ (μ i))⟩
  · simpa [energy,measureReal_def] using hb

theorem Bounded.add (hx : Bounded l μ X) (hy : Bounded l μ Y) :
    Bounded l μ (fun i => X i + Y i) := by
  refine ⟨fun i => (hx.all i).add (hy.all i), fun n => ?_⟩
  obtain ⟨C,hC⟩ := hx.bound n
  obtain ⟨D,hD⟩ := hy.bound n
  refine ⟨2^(2*n-1) * (C+D), ?_⟩
  filter_upwards [hC,hD] with i hi hj
  exact (energy_add (hx.all i) (hy.all i) n).trans
    (mul_le_mul_of_nonneg_left (add_le_add hi hj) (by positivity))

theorem Bounded.mul (hx : Bounded l μ X) (hy : Bounded l μ Y) :
    Bounded l μ (fun i => X i * Y i) := by
  refine ⟨fun i => (hx.all i).mul (hy.all i), fun n => ?_⟩
  obtain ⟨C,hC⟩ := hx.bound (2*n)
  obtain ⟨D,hD⟩ := hy.bound (2*n)
  refine ⟨Real.sqrt C * Real.sqrt D, ?_⟩
  filter_upwards [hC,hD] with i hi hj
  exact (energy_mul (hx.all i) (hy.all i) n).trans
    (mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem Vanishes.bounded (hx : Vanishes l μ X)
    (hb : ∃ C : ℝ, ∀ᶠ i in l, (μ i Set.univ).toReal ≤ C) : Bounded l μ X := by
  refine ⟨hx.all, fun n => ?_⟩
  cases n with
  | zero => simpa [energy,measureReal_def] using hb
  | succ n =>
    exact ⟨1, (hx.limit _ (Nat.succ_pos _)).eventually
      (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))⟩

theorem Vanishes.neg (hx : Vanishes l μ X) : Vanishes l μ (fun i => -X i) :=
  ⟨fun i => (hx.all i).neg, fun n hn => by simpa only [energy_neg] using hx.limit n hn⟩

theorem Vanishes.add (hx : Vanishes l μ X) (hy : Vanishes l μ Y) :
    Vanishes l μ (fun i => X i + Y i) := by
  refine ⟨fun i => (hx.all i).add (hy.all i), fun n hn => ?_⟩
  have hh := tendsto_const_nhds (x := (2:ℝ)^(2*n-1)) |>.mul
    ((hx.limit n hn).add (hy.limit n hn))
  exact squeeze_zero' (.of_forall fun i => energy_nonneg (μ i) (X i + Y i) n)
    (.of_forall fun i => energy_add (hx.all i) (hy.all i) n)
    (by simpa only [add_zero,mul_zero] using hh)

theorem Vanishes.mul_bounded (hx : Vanishes l μ X) (hy : Bounded l μ Y) :
    Vanishes l μ (fun i => X i * Y i) := by
  refine ⟨fun i => (hx.all i).mul (hy.all i), fun n hn => ?_⟩
  obtain ⟨C,hC⟩ := hy.bound (2*n)
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (hx.limit (2*n) (by omega))
  have ht' := ht.mul (tendsto_const_nhds (x := Real.sqrt C))
  refine squeeze_zero' (.of_forall fun i => energy_nonneg (μ i) (X i * Y i) n) ?_
    (by simpa only [Function.comp_apply,Real.sqrt_zero,zero_mul] using ht')
  filter_upwards [hC] with i hi
  exact (energy_mul (hx.all i) (hy.all i) n).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
