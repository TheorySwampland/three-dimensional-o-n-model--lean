module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Cone

/-! A transverse slice at squared radius T is a dilate of the projected
phase event. The removed boundary is null even in dimension zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set
open scoped Pointwise ENNReal

variable {N : ℕ+} {i j : Fin N}

def coneSlice (i j : Fin N) (A : Set (Spin N)) (z : Circle) (T : ℝ) : Set (Transverse i j) :=
  {x | ‖x‖^2 < T ∧ conePoint i j x z T ∈ spinCone A}

def phaseEvent (h : i ≠ j) (A : Set (Spin N)) (z : Circle) : Set (Disc i j) :=
  {u | joinSpin h (u,z) ∈ A}

theorem coneSlice_outside (h : i ≠ j) (A : Set (Spin N)) (z : Circle)
    {T : ℝ} (ht : T ∉ Ioo (0 : ℝ) 1) : coneSlice i j A z T = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hx'⟩
  have hn := norm_mem_spinCone hx'
  have he := conePoint_norm h x z hx.le
  apply ht
  rw [← he]
  exact ⟨sq_pos_of_pos hn.1,pow_lt_one₀ hn.1.le hn.2 (by decide)⟩

theorem coneSlice_eq (h : i ≠ j) (A : Set (Spin N)) (z : Circle)
    {T : ℝ} (ht : T ∈ Ioo (0 : ℝ) 1) :
    coneSlice i j A z T =
      (Real.sqrt T) • ((Subtype.val '' phaseEvent h A z) \ Metric.sphere (0 : Transverse i j) 1) := by
  have hr : Real.sqrt T ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr ht.1,(Real.sqrt_lt' one_pos).mpr (by simpa using ht.2)⟩
  have hn (v : Transverse i j) : ‖Real.sqrt T • v‖^2 < T ↔ ‖v‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt ht.1.le]
    exact (mul_lt_iff_lt_one_right ht.1).trans
      (by simp)
  ext x
  constructor
  · intro hx
    obtain ⟨v,rfl⟩ : ∃ v, Real.sqrt T • v = x :=
      ⟨(Real.sqrt T)⁻¹ • x,smul_inv_smul₀ hr.1.ne' _⟩
    have hv := (hn v).mp hx.1
    let u : Disc i j := ⟨v,by rw [Metric.mem_closedBall,dist_zero_right]; exact hv.le⟩
    have hu : joinSpin h (u,z) ∈ A := by
      rw [← scaled_mem_spinCone hr,← conePoint_smul h u z ht.1.le]
      exact hx.2
    exact Set.mem_smul_set.mpr ⟨v,⟨⟨u,hu,rfl⟩,by simpa [Metric.mem_sphere] using hv.ne⟩,rfl⟩
  · intro hx
    obtain ⟨_,⟨⟨u,hu,rfl⟩,hv⟩,rfl⟩ := Set.mem_smul_set.mp hx
    have hlt : ‖u.val‖ < 1 := lt_of_le_of_ne (disc_norm_le u)
      (by simpa only [Metric.mem_sphere,dist_zero_right] using hv)
    refine ⟨(hn _).mpr hlt,?_⟩
    rw [conePoint_smul h u z ht.1.le,scaled_mem_spinCone hr]
    exact hu

def radialScale (d : ℕ) (T : ℝ) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal |Real.sqrt t ^ d|) T

theorem measurable_radialScale (d : ℕ) : Measurable (radialScale d) :=
  ((continuous_id.sqrt.pow d).abs.measurable.ennreal_ofReal).indicator measurableSet_Ioo

theorem volume_coneSlice (h : i ≠ j) (A : Set (Spin N)) (z : Circle) (T : ℝ) :
    volume (coneSlice i j A z T) =
      radialScale (Module.finrank ℝ (Transverse i j)) T * discVolume i j (phaseEvent h A z) := by
  by_cases ht : T ∈ Ioo (0 : ℝ) 1
  · rw [coneSlice_eq h A z ht,Measure.addHaar_smul,
      measure_sdiff_null (Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero),
      discVolume,comap_subtypeVal_apply measurableSet_closedBall,radialScale,indicator_of_mem ht]
  · rw [coneSlice_outside h A z ht,measure_empty,radialScale,indicator_of_notMem ht,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
