module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.History

/-! The signed score restricted to a rectangle of past outcomes.
Linearity in either conditional probability permits telescoping on
the two histories without ever sampling overlapping regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

variable {A B U V : Finset Site} {F G : Pair} {μ : Spatial.Law}
    {f g r : Spins → ℝ}

def value (μ : Spatial.Law) (F G : Pair) (f g : Spins → ℝ) :=
  (∫ σ, f σ * g σ * F σ σ ∂μ.toMeasure) +
    ∫ p : Spins × Spins, f p.1 * g p.2 * G p.1 p.2 ∂μ.toMeasure.prod μ.toMeasure

theorem int_diag (μ : Spatial.Law) (hF : Continuous F.uncurry)
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun σ => f σ * g σ * F σ σ) μ.toMeasure := by
  have hd : Continuous (fun σ : Spins => F σ σ) :=
    hF.comp (show Continuous (fun σ : Spins => (σ,σ)) from continuous_id.prodMk continuous_id)
  exact Spatial.integrable μ ((hf.mul hg).mul hd)

theorem int_prod (μ : Spatial.Law) (hG : Continuous G.uncurry)
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun p : Spins × Spins => f p.1 * g p.2 * G p.1 p.2)
      (μ.toMeasure.prod μ.toMeasure) :=
  (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).mul hG).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem Witness.add_left (h : Witness U V F G) (μ : Spatial.Law)
    (hf : Continuous f) (hr : Continuous r) (hg : Continuous g) :
    value μ F G (f+r) g = value μ F G f g + value μ F G r g := by
  simp only [value,Pi.add_apply,add_mul]
  rw [integral_add (int_diag μ h.slope.continuous hf hg) (int_diag μ h.slope.continuous hr hg),
    integral_add (int_prod μ h.intercept.continuous hf hg)
      (int_prod μ h.intercept.continuous hr hg),add_add_add_comm]

theorem Witness.add_right (h : Witness U V F G) (μ : Spatial.Law)
    (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    value μ F G f (g+r) = value μ F G f g + value μ F G f r := by
  simp only [value,Pi.add_apply,mul_add,add_mul]
  rw [integral_add (int_diag μ h.slope.continuous hf hg) (int_diag μ h.slope.continuous hf hr),
    integral_add (int_prod μ h.intercept.continuous hf hg)
      (int_prod μ h.intercept.continuous hf hr),add_add_add_comm]

theorem Witness.initial (h : Witness U V F G) (μ : Spatial.Law) :
    value μ F G (fun _ => 1) (fun _ => 1) =
      (∫ σ, F σ σ ∂μ.toMeasure) + ∫ σ, ∫ τ, G σ τ ∂μ.toMeasure ∂μ.toMeasure := by
  have hi := h.intercept.continuous.integrable_of_hasCompactSupport
    (μ := μ.toMeasure.prod μ.toMeasure) (.of_compactSpace _)
  simp only [value,one_mul]
  exact congrArg (_ + ·) (integral_prod _ hi)

theorem Witness.left_sum (h : Witness U V F G) (μ : Spatial.Law)
    (S : Finset (BondState A)) (hg : Continuous g) :
    value μ F G (row S) g = ∑ u ∈ S, value μ F G (kernel u) g := by
  simp only [value,row,Finset.sum_mul,Finset.sum_add_distrib]
  rw [integral_finsetSum _ (fun u _ => int_diag μ h.slope.continuous (continuous_kernel u) hg),
    integral_finsetSum _ (fun u _ => int_prod μ h.intercept.continuous (continuous_kernel u) hg)]

theorem Witness.right_sum (h : Witness U V F G) (μ : Spatial.Law)
    (hf : Continuous f) (T : Finset (BondState B)) :
    value μ F G f (row T) = ∑ v ∈ T, value μ F G f (kernel v) := by
  simp only [value,row,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  rw [integral_finsetSum _ (fun v _ => int_diag μ h.slope.continuous hf (continuous_kernel v)),
    integral_finsetSum _ (fun v _ => int_prod μ h.intercept.continuous hf (continuous_kernel v))]

theorem Witness.atom (h : Witness U V F G) (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    value μ F G (kernel u) (kernel v) = coupled μ u v F + separate μ u v G := by
  rw [separate_point μ u v h.intercept.continuous]
  rfl

theorem Witness.cells (h : Witness U V F G) (μ : Spatial.Law)
    (S : Finset (BondState A)) (T : Finset (BondState B)) {E : ℝ}
    (he : ∀ u ∈ S, ∀ v ∈ T, coupled μ u v F + separate μ u v G ≤
      E * (Band.weight μ u * Band.weight μ v)) :
    value μ F G (row S) (row T) ≤ E * (mass μ S * mass μ T) := by
  rw [h.left_sum μ S (row_continuous T),mass,mass,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [h.right_sum μ (continuous_kernel u),Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => (h.atom μ u v).trans_le (he u hu v hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
