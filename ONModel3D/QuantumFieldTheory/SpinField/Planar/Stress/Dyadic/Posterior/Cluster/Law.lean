module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Record

/-! Joint posterior of the signal and velocity records at selected sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

open StatisticalMechanics.FixedCenter.Five

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
    {n : ℕ} {c B R : ℝ}

abbrev Data (n : ℕ) := Fin n → Record

def tuple (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (i : Fin n → I) (b : Fin n → Axis) (ω : Ω) : Data n :=
  fun k => record S V (i k) (b k) ω

def value (y : I × Fin 2 → ℝ) (i : Fin n → I) (k : Fin n) (x : Data n) : ℝ :=
  readScore (fun j => y (i k,j)) (x k)

def joint (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (y : I × Fin 2 → ℝ) (i : Fin n → I) (b : Fin n → Axis) : Measure (Data n) :=
  image ν S y (tuple S V i b)

omit [Fintype I] in
theorem measurable_tuple (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : Fin n → I) (b : Fin n → Axis) : Measurable (tuple S V i b) :=
  Measurable.of_eval fun k => measurable_record hS hV (i k) (b k)

omit [Fintype I] in
theorem measurable_value (y : I × Fin 2 → ℝ) (i : Fin n → I) (k : Fin n) :
    Measurable (value y i k) :=
  (measurable_readScore _).comp (measurable_pi_apply k)

theorem joint_probability (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (y : I × Fin 2 → ℝ) (i : Fin n → I) (b : Fin n → Axis) :
    IsProbabilityMeasure (joint ν S V y i b) :=
  image_probability ν hS y (measurable_tuple hS hV i b)

theorem measurable_joint (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : Fin n → I) (b : Fin n → Axis) :
    Measurable fun y => joint ν S V y i b :=
  measurable_image (P := fun _ => ν) (Kernel.const _ ν.toMeasure) (fun _ => rfl) hS
    measurable_id (F := fun _ => tuple S V i b) ((measurable_tuple hS hV i b).comp measurable_snd)

private theorem integrable_post_abs {X : Ω → ℝ} {y : I × Fin 2 → ℝ} {d : ℕ} {A : ℝ}
    (h : Bound ν S y X d A) (hS : ∀ u, Measurable (S u)) :
    Integrable (fun ω => |X ω| ^ d) (Heat.post ν.toMeasure (table S) 1 y) := by
  have hm : Measurable (fun ω => Heat.pdf 1 (table S ω) y /
      Heat.density ν.toMeasure (table S) 1 y) :=
    (Heat.measurable_pdf_left (measurable_table hS) _ _).div measurable_const
  have hd := (Heat.density_pos ν.toMeasure (measurable_table hS) one_pos y).le
  rw [Heat.post, integrable_withDensity_iff hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (Heat.pdf_nonneg _ _ _) hd)]
  simp only [gaussian_product, ← mul_div_assoc, mul_left_comm (|X _| ^ d)
      (((2 * Real.pi) ^ Fintype.card I)⁻¹)]
  exact (h.integrable.const_mul _).div_const _

theorem joint_envelope (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    {y : I × Fin 2 → ℝ} (hy : size y ≤ R) (i : Fin n → I) (b : Fin n → Axis) :
    Envelope (joint ν S V y i b) (value y i) c B R := by
  have hs := fun u => (hS u).measurable
  have hv := fun k a j => (hV k a j).measurable
  have ht := measurable_tuple hs hv i b
  intro k d
  have hu := score_bound hc hB hS hV y (i k) (b k) (2*d)
  have hm := (measurable_value y i k).pow_const d
  have hb := hu.posterior_le hs
  have hi := integrable_post_abs hu hs
  rw [posterior_eq_integral ν hs y] at hb
  have he (x : ℝ) : |x| ^ (2*d) = (x ^ d) ^ 2 := by
    rw [Nat.mul_comm, pow_mul, ← abs_pow, sq_abs]
  simp only [he] at hb hi
  have hz := scoreCost_pos hc hB (2*d)
  have hr := size_pos y
  refine ⟨hm, ?_, ?_⟩
  · exact (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable ht.aemeasurable).mpr hi
  · rw [joint, image, integral_map ht.aemeasurable (hm.pow_const 2).aestronglyMeasurable]
    refine hb.trans ?_
    rw [← pow_mul, Nat.mul_comm d 2]
    gcongr

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
