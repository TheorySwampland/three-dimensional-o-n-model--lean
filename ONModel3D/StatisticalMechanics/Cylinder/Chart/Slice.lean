module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Cone
import Mathlib.Tactic

/-! Sections of the open unit cone at fixed positive heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

variable {A : Set (Spin N)} {r : ℝ}

theorem pack_smul (r : ℝ) (y : Field N) : pack (r • y, r) = r • pack (y, 1) := by
  apply PiLp.ext
  intro i
  change pack (r • y, r) i = r * pack (y, 1) i
  rcases (Fin.zero_le i).eq_or_lt with h | h
  · subst i
    rw [pack_zero, pack_zero, mul_one]
  rw [pack_axis _ _ ⟨i, h⟩, pack_axis _ _ ⟨i, h⟩]
  rfl

theorem pack_ray (r : ℝ) (y : Field N) : pack (r • y, r) = (r / height y) • (ray y).val := by
  rw [pack_smul]
  change _ = (r / height y) • height y • pack (y, 1)
  rw [smul_smul, div_mul_cancel₀ _ (height_pos y).ne']

theorem pack_height_pos (hu : A ⊆ upper N) {z : Field N} (hz : pack (z, r) ∈ spinCone A) :
    0 < r := by
  obtain ⟨s, hs, _, ⟨x, hx, rfl⟩, he⟩ := Set.mem_smul.mp hz
  have h : s * x.val 0 = r := (congrArg (fun v : SpinSpace N => v 0) he).trans (pack_zero z r)
  exact h ▸ mul_pos hs.1 (show 0 < x.val 0 from hu hx)

theorem pack_mem_cone (A : Set (Spin N)) (hr : 0 < r) (y : Field N) :
    pack (r • y, r) ∈ spinCone A ↔ ray y ∈ A ∧ r ∈ Ioo 0 (height y) := by
  rw [pack_ray]
  have h₀ := div_pos hr (height_pos y)
  have h₁ : r / height y < 1 ↔ r < height y := div_lt_one (height_pos y)
  constructor
  · intro h
    have hh : r / height y ∈ Ioo (0:ℝ) 1 := by
      simpa only [norm_smul, Real.norm_of_nonneg h₀.le, norm_eq_of_mem_sphere, mul_one]
        using norm_mem_spinCone h
    exact ⟨(scaled_mem_spinCone hh _ _).mp h, hr, h₁.mp hh.2⟩
  rintro ⟨hy, _, hh⟩
  exact (scaled_mem_spinCone ⟨h₀, h₁.mpr hh⟩ _ _).mpr hy

def slice (A : Set (Spin N)) (r : ℝ) : Set (Field N) :=
  {y | ray y ∈ A ∧ r ∈ Ioo 0 (height y)}

theorem measurableSet_slice (ha : MeasurableSet A) (r : ℝ) : MeasurableSet (slice A r) :=
  ((continuous_ray N).measurable ha).inter
    ((measurableSet_lt measurable_const measurable_const).inter (measurableSet_lt measurable_const (continuous_height N).measurable))

theorem slice_volume (hu : A ⊆ upper N) (r : ℝ) :
    volume {z | pack (z, r) ∈ spinCone A} =
      ENNReal.ofReal (r ^ (N.val - 1)) * volume (slice A r) := by
  by_cases h : 0 < r
  · have he : {z | pack (z, r) ∈ spinCone A} = r • slice A r := by
      ext z
      rw [mem_smul_set, mem_ofPred_eq]
      constructor
      · intro hz
        refine ⟨r⁻¹ • z, (pack_mem_cone A h _).mp ?_, smul_inv_smul₀ h.ne' _⟩
        rwa [smul_inv_smul₀ h.ne']
      rintro ⟨y, hy, rfl⟩
      exact (pack_mem_cone A h _).mpr hy
    rw [he, Measure.addHaar_smul_of_nonneg volume h.le, finrank_field]
  have h₀ : {z | pack (z, r) ∈ spinCone A} = ∅ :=
    eq_empty_of_forall_notMem fun _ hz => h (pack_height_pos hu hz)
  have h₁ : slice A r = ∅ := eq_empty_of_forall_notMem fun _ hy => h hy.2.1
  simp [h₀, h₁]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
