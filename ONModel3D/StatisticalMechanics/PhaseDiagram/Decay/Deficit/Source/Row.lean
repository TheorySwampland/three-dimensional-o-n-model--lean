module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Amplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sided

/-! The row sums of the covariance of the amplitudes at a record. The covariance is
the two-point function of the second charge, whose axial profile grows inwards
less than the third power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem slab_radius {s w : ℝ} {R : ℕ} {x : Site} (hx : x ∈ slab s w R) : radius x ≤ R := by
  have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  refine radius_le_iff.mpr fun k => ?_
  have h1 : -(R:ℤ) ≤ x k := h.1 k
  have h2 : x k ≤ (R:ℤ) := h.2 k
  omega

theorem source_row (h : Setting β ν i j) : SourceRow i j ν := by
  intro η hη hη' C₀
  have p := profile h.state h.ne
  obtain ⟨C, R₀, hR₀, hrec'⟩ := record_multiple (ρ := 1 + η) h.state h.ne (by linarith) C₀
    (M := 2) (by norm_num)
  obtain ⟨B, hB, hb⟩ := double_record (ρ := 1 + η) h.state h.ne (by linarith) C
  refine ⟨8 * B, R₀, fun R hR hrec x hx => ?_⟩
  have h1 := hb (2 * R) (by omega) (hrec' R hR hrec)
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  have hN₃ : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have hq : ((N:ℝ) - 2) / (2 * N) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : ∑ y ∈ slab 1 1 R, charge i j 2 ν (y - x) ≤ ∑ z ∈ box (2 * R), charge i j 2 ν z := by
    rw [← Finset.sum_image (s := slab 1 1 R) (g := fun y => y - x) (f := fun z => charge i j 2 ν z)
      fun _ _ _ _ he => sub_left_injective he]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ =>
      p.double_charge_nonneg z
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [← radius_le]
    have := radius_add y (-x)
    rw [radius_neg, ← sub_eq_add_neg] at this
    have := slab_radius hx
    have := slab_radius hy
    omega
  have h3 : double i j ν (2 * R) ^ 2 ≤ double i j ν R ^ 2 :=
    pow_le_pow_left₀ (p.double_pos _).le (p.double_anti (by omega)) 2
  have h4 : 0 ≤ ∑ y ∈ slab 1 1 R, charge i j 2 ν (y - x) :=
    Finset.sum_nonneg fun y _ => p.double_charge_nonneg _
  simp only [link_amp h.state h.ne, ← Finset.mul_sum]
  calc _ ≤ 1 * ∑ y ∈ slab 1 1 R, charge i j 2 ν (y - x) := mul_le_mul_of_nonneg_right hq h4
    _ ≤ B * (((2 * R : ℕ) : ℝ) ^ 3 * double i j ν (2 * R) ^ 2) := by
      rw [one_mul]
      exact h2.trans h1
    _ ≤ B * (((2 * R : ℕ) : ℝ) ^ 3 * double i j ν R ^ 2) := by gcongr
    _ = _ := by unfold unit; push_cast; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
