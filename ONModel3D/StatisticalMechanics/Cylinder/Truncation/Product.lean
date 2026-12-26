module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Kernel

/-! Combine the fourth-moment bounds for the zero mode and a finite set of Fourier pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {a b : X → ℝ} {c d : Y → ℝ} {K J : ℝ}

def tensor (a : X → ℝ) (c : Y → ℝ) (p : X × Y) : ℝ := a p.1 * c p.2

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem continuous_tensor (ha : Continuous a) (hc : Continuous c) : Continuous (tensor a c) :=
  (ha.comp continuous_fst).mul (hc.comp continuous_snd)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem overlap [SFinite μ] [SFinite ν] (a b : X → ℝ) (c d : Y → ℝ) :
    (∫ p, tensor a c p * tensor b d p ∂μ.prod ν) =
      (∫ x, a x * b x ∂μ) * (∫ y, c y * d y ∂ν) := by
  rw [← integral_prod_mul]
  exact integral_congr_ae <| ae_of_all _ fun p => mul_mul_mul_comm _ _ _ _

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem square [SFinite μ] [SFinite ν] (a : X → ℝ) (c : Y → ℝ) :
    (∫ p, tensor a c p ^ 2 ∂μ.prod ν) = (∫ x, a x ^ 2 ∂μ) * (∫ y, c y ^ 2 ∂ν) := by
  simpa only [sq] using overlap (μ := μ) (ν := ν) a a c c

theorem density [SFinite μ] [SFinite ν] (h : Density μ a b K) (h' : Density ν c d J) :
    Density (μ.prod ν) (tensor a c) (tensor b d) (K * J) := by
  have he (p : X × Y) : tensor a c p ^ 4 / tensor b d p ^ 2 =
      (a p.1 ^ 4 / b p.1 ^ 2) * (c p.2 ^ 4 / d p.2 ^ 2) := by
    rw [tensor, tensor, mul_pow, mul_pow, div_mul_div_comm]
  refine ⟨continuous_tensor h.ca h'.ca, continuous_tensor h.cb h'.cb,
    fun p => mul_pos (h.pa _) (h'.pa _), fun p => mul_pos (h.pb _) (h'.pb _),
    by rw [square, h.na, h'.na, one_mul], by rw [square, h.nb, h'.nb, one_mul], ?_, ?_⟩
  · exact (h.fourth.mul_prod h'.fourth).congr (ae_of_all _ fun p => (he p).symm)
  · simp_rw [he]
    rw [integral_prod_mul (fun x => a x ^ 4 / b x ^ 2) (fun y => c y ^ 4 / d y ^ 2)]
    exact mul_le_mul h.bound h'.bound (integral_nonneg fun _ => by positivity)
      ((integral_nonneg fun _ => by positivity).trans h.bound)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
