module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Price

/-! Both the price of the endpoint comparison and the price of the
rigid motion involve the fourth root of the same local error. Hence
they can be averaged together, with a single fourth-root loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open MeasureTheory

variable {a B d C h E E' F : ℝ}

def total (k : ℕ) (u : Test) (a B d C h E F : ℝ) : ℝ :=
  let D := count k d * h⁻¹ ^ 3
  let G := Probe.motionWeight a B * D ^ 2 * F
  factor k a B d C * h⁻¹ ^ 33 * Real.sqrt (Real.sqrt E) +
    144 * D ^ 2 * rigidCost u (span d) C * (shiftPrice h a B D (span d) E + G)

theorem total_split (k : ℕ) (u : Test) (a B d C h E F : ℝ) :
    total k u a B d C h E F =
      total k u a B d C h 1 0 * Real.sqrt (Real.sqrt E) +
      total k u a B d C h 0 1 * F := by
  have he (D R : ℝ) :
      shiftPrice h a B D R E = shiftPrice h a B D R 1 * Real.sqrt (Real.sqrt E) := by
    simp only [shiftPrice,axisPrice,channelPrice,Real.sqrt_one]
    ring
  have hz (D R : ℝ) : shiftPrice h a B D R 0 = 0 := by
    simp [shiftPrice,axisPrice,channelPrice]
  simp only [total,he,hz,Real.sqrt_zero,Real.sqrt_one]
  ring

theorem axisPrice_pos (k : ℕ) (ha : 0 < a) (hB : 1 ≤ B) (hd : 0 < d) (hh : 0 < h) :
    0 < axisPrice h a B (count k d * h⁻¹ ^ 3) (span d) 1 := by
  have ht := count_pos k hd
  have hs := zero_lt_one.trans_le (span_one hd)
  have hc := coefficient_pos ha hB
  simp only [axisPrice,motionSlots,channelPrice,Real.sqrt_one]
  positivity

theorem total_one_pos (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hh : 0 < h) :
    0 < total k u a B d C h 1 0 := by
  have ht := count_pos k hd
  have hg := factor_pos k ha hB hd hC
  have hs := rigidCost_pos u (span_one hd) hC
  have hc := axisPrice_pos k ha hB hd hh
  simp only [total,Real.sqrt_one,mul_zero,add_zero,shiftPrice]
  positivity

theorem total_mono (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hh : 0 < h) (he : E ≤ E') :
    total k u a B d C h E F ≤ total k u a B d C h E' F := by
  rw [total_split k u a B d C h E F,total_split k u a B d C h E' F]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt he))
    (total_one_pos k u ha hB hd hC hh).le) le_rfl

theorem total_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ}
    (k : ℕ) (u : Test) (ha : 0 < a) (hB : 1 ≤ B)
    (hd : 0 < d) (hC : 0 < C) (hh : 0 < h) (F : ℝ)
    (hi : Integrable V μ) (hp : ∀ η, 0 ≤ V η) :
    Integrable (fun η => total k u a B d C h (V η) F) μ ∧
      (∫ η, total k u a B d C h (V η) F ∂μ) ≤
        total k u a B d C h (∫ η, V η ∂μ) F := by
  obtain ⟨hj,he⟩ := quarter_integral hi hp
  let X := total k u a B d C h 1 0
  let Y := total k u a B d C h 0 1 * F
  have hy : Integrable (fun _ : Ω => Y) μ := integrable_const _
  simp_rw [fun η => total_split k u a B d C h (V η) F]
  refine ⟨(hj.const_mul X).add hy,?_⟩
  rw [integral_add (hj.const_mul X) hy,integral_const_mul,integral_const,
    probReal_univ,one_smul,total_split k u a B d C h (∫ η, V η ∂μ) F]
  exact add_le_add (mul_le_mul_of_nonneg_left he (total_one_pos k u ha hB hd hC hh).le)
    le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
