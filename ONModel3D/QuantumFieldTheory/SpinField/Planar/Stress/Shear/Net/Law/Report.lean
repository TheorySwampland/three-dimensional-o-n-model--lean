module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field

/-! The true-prior cumulant, averaged over report noise, uses only its
signal windows. Its ordinary square norm costs at most a fixed polynomial
in the number of reporting sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open Fixed.Construction Fixed.Construction.Posterior Fixed.Construction.Mesh.Grid
open QFTInfra.Foundation

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {ν : ProbabilityMeasure Ω}
  {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
  {c B : ℝ}

theorem twelfth_bound (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ u, Controlled ν c B (S u)) :
    Integrable (fun ω => twelfth (fun u => S u ω)) ν.toMeasure ∧
      (∫ ω, twelfth (fun u => S u ω) ∂ν.toMeasure) ≤
        Fintype.card (I × Fin 2) * momentCost c B 12 := by
  have hu (u) : Integrable (fun ω => (S u ω)^12) ν.toMeasure ∧
      (∫ ω, (S u ω)^12 ∂ν.toMeasure) ≤ momentCost c B 12 := by
    simpa only [Even.pow_abs (show Even 12 by decide)] using (hS u).abs_moment hc hB 12
  refine ⟨integrable_finsetSum _ (fun u _ => (hu u).1), ?_⟩
  unfold twelfth
  rw [integral_finsetSum _ (fun u _ => (hu u).1)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun u _ => (hu u).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

def cost (c B : ℝ) := mixedCost c B * 5^3 * (1 + momentCost c B 12 + noiseMoment)

theorem cost_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < cost c B := by
  have ha := mixedCost_pos hc hB
  have hb := momentCost_pos hc hB 12
  have hn := noiseMoment_nonneg
  unfold cost
  positivity

theorem meanMixed_square (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    (∫ ω, meanMixed ν S V n i b (fun u => S u ω) ^ 2 ∂ν.toMeasure) ≤
      (cost c B * dimension I ^ 4) ^ 2 := by
  let D := (Fintype.card (I × Fin 2) : ℝ)
  let w := momentCost c B 12
  let a := mixedCost c B ^ 2 * (5 * dimension I) ^ 6
  have ha : 0 ≤ a := by unfold a; positivity
  have hw : 0 < w := momentCost_pos hc hB 12
  have hn := noiseMoment_nonneg
  obtain ⟨hi, hb⟩ := twelfth_bound hc hB hS
  have hp := (memLp_meanMixed hc hB hS hV n i b).integrable_sq
  have hj := (((integrable_const (1:ℝ)).add hi).add
    (integrable_const (D * noiseMoment))).const_mul a
  refine (integral_mono hp hj (fun ω => meanMixed_sq hc hB hS hV n i b _)).trans ?_
  simp only [Pi.add_apply, integral_const_mul]
  rw [integral_add (show Integrable (fun ω => 1 + twelfth (fun u => S u ω)) ν.toMeasure
      from (integrable_const 1).add hi) (integrable_const _),
    integral_add (integrable_const 1) hi]
  simp only [integral_const, probReal_univ, one_smul]
  have he : 1 + D*w + D*noiseMoment ≤ (1 + w + noiseMoment) ^ 2 * dimension I ^ 2 := by
    have hd : 0 ≤ D := Nat.cast_nonneg _
    rw [show dimension I = 1+D from rfl, ← mul_pow]
    refine le_trans (b := (1 + w + noiseMoment)*(1+D)) ?_ ?_
    · nlinarith only [hw,hn,hd]
    · exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by decide)
  exact (mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl hb) le_rfl).trans he)
    ha).trans_eq (by unfold a cost w; ring)

variable {μ : FieldLaw 2} {x : Point 2} {r : ℝ}
  {f : I × Fin 2 → SpinTest 2} {W : I → Axis → Fin 2 → Field 2 → ℝ}

theorem norm_sq_toLp {Y : Field 2 → ℝ} (h : MemLp Y 2 μ.toMeasure) :
    ‖h.toLp Y‖^2 = ∫ ω, Y ω ^ 2 ∂μ.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with ω he
  rw [he, sq]

theorem meanMixed_local (hm : RegularLaw μ) (hf : ∀ u, Inside x r (f u))
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled μ c B (fun ω => ω (f u)))
    (hV : ∀ i b j, Controlled μ c B (W i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    let Y := (memLp_meanMixed hc hB hS hV n i b).toLp _
    Y ∈ localSpace μ x r ∧ ‖Y‖ ≤ cost c B * dimension I ^ 4 := by
  refine ⟨local_mem hm hf (measurable_meanMixed μ (fun u => (hS u).measurable)
    (fun j a k => (hV j a k).measurable) n i b) _, ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (cost_pos hc hB).le (by positivity))
  rw [norm_sq_toLp]
  exact meanMixed_square hc hB hS hV n i b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
