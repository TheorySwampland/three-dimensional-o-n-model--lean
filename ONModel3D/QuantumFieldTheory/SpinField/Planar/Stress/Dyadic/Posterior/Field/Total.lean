module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Variation

/-! Moving all channels of a Gaussian table and the posterior observable together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

variable {I : Type}

theorem Family.sum {U : Type} [TopologicalSpace U] {F : I → U → Ω → ℝ} (s : Finset I)
    (hf : ∀ i ∈ s, Family ν (F i)) : Family ν (fun t ω => ∑ i ∈ s, F i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Family.fixed (Window.const ν 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

variable [Fintype I] {S V : ℝ → I → Ω → ℝ} {X Y : ℝ → Ω → ℝ}

def totalScore (S V : I → Ω → ℝ) (y : I → ℝ) (ω : Ω) : ℝ :=
  ∑ i, (y i - S i ω) * V i ω

theorem Family.total_score (hS : ∀ i, Family ν (fun t => S t i))
    (hV : ∀ i, Family ν (fun t => V t i)) (y : I → ℝ) :
    Family ν (fun t => totalScore (S t) (V t) y) :=
  Family.sum (F := fun i t ω => (y i - S t i ω) * V t i ω) Finset.univ fun i _ =>
    ((Family.fixed (Window.const ν (y i))).sub (hS i)).mul (hV i)

theorem Family.likelihood_fixed (hS : ∀ i, Family ν (fun t => S t i)) (y : I → ℝ) :
    Family ν (fun t => likelihood (S t) y) := by
  refine ⟨fun t => measurable_likelihood (fun u => (hS u).measurable t) _, ?_,
    fun _ => ⟨_, Window.const ν 1, .of_forall fun t ω => ?_⟩⟩
  · intro ω
    unfold likelihood
    exact ((continuous_finsetSum _ (fun u _ =>
      (continuous_const.sub ((hS u).continuous ω)).pow 2)).neg.div_const _).rexp
  rw [abs_of_pos (likelihood_pos _ _ _)]
  exact likelihood_le_one _ _ _

omit [MeasurableSpace Ω] in
theorem hasDerivAt_likelihood (hd : ∀ t i ω, HasDerivAt (fun r => S r i ω) (V t i ω) t)
    (y : I → ℝ) (t : ℝ) (ω : Ω) :
    HasDerivAt (fun r => likelihood (S r) y ω)
      (totalScore (S t) (V t) y ω * likelihood (S t) y ω) t := by
  have hx (i : I) : HasDerivAt (fun r => (y i - S r i ω) ^ 2)
      (-2 * ((y i - S t i ω) * V t i ω)) t := by
    convert ((hd t i ω).const_sub (y i)).fun_pow 2 using 1
    norm_num
    ring
  have hu := ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hx i)).neg.div_const 2).exp
  simp only [← Finset.mul_sum, Pi.neg_apply] at hu
  unfold likelihood totalScore
  convert hu using 1
  ring

theorem hasDerivAt_evidence (hS : ∀ i, Family ν (fun t => S t i))
    (hV : ∀ i, Family ν (fun t => V t i))
    (hd : ∀ t i ω, HasDerivAt (fun r => S r i ω) (V t i ω) t) (y : I → ℝ) (t : ℝ) :
    HasDerivAt (fun r => ∫ ω, likelihood (S r) y ω ∂ν.toMeasure)
      (∫ ω, totalScore (S t) (V t) y ω * likelihood (S t) y ω ∂ν.toMeasure) t := by
  have hl := Family.likelihood_fixed hS y
  exact hl.derivative ((Family.total_score hS hV y).mul hl) (hasDerivAt_likelihood hd y) t

theorem hasDerivAt_log_evidence (hS : ∀ i, Family ν (fun t => S t i))
    (hV : ∀ i, Family ν (fun t => V t i))
    (hd : ∀ t i ω, HasDerivAt (fun r => S r i ω) (V t i ω) t) (y : I → ℝ) (t : ℝ) :
    HasDerivAt (fun r => Real.log (∫ ω, likelihood (S r) y ω ∂ν.toMeasure))
      (posterior ν (S t) y (totalScore (S t) (V t) y)) t :=
  (hasDerivAt_evidence hS hV hd y t).log
    (evidence_pos ν (fun i => (hS i).measurable t) y).ne'

theorem hasDerivAt_weighted (hS : ∀ i, Family ν (fun t => S t i))
    (hV : ∀ i, Family ν (fun t => V t i)) (hX : Family ν X) (hY : Family ν Y)
    (hd : ∀ t i ω, HasDerivAt (fun r => S r i ω) (V t i ω) t)
    (hdX : ∀ t ω, HasDerivAt (fun r => X r ω) (Y t ω) t) (y : I → ℝ) (t : ℝ) :
    HasDerivAt (fun r => ∫ ω, X r ω * likelihood (S r) y ω ∂ν.toMeasure)
      ((∫ ω, Y t ω * likelihood (S t) y ω ∂ν.toMeasure) +
        ∫ ω, (X t * totalScore (S t) (V t) y) ω * likelihood (S t) y ω ∂ν.toMeasure) t := by
  have hl := Family.likelihood_fixed hS y
  have hs := Family.total_score hS hV y
  simp only [Pi.mul_apply]
  rw [← integral_add ((hY.mul hl).integrable t) (((hX.mul hs).mul hl).integrable t)]
  refine (hX.mul hl).derivative ((hY.mul hl).add ((hX.mul hs).mul hl)) ?_ t
  intro u ω
  simpa only [mul_assoc] using (hdX u ω).fun_mul (hasDerivAt_likelihood hd y u ω)

theorem hasDerivAt_posterior (hS : ∀ i, Family ν (fun t => S t i))
    (hV : ∀ i, Family ν (fun t => V t i)) (hX : Family ν X) (hY : Family ν Y)
    (hd : ∀ t i ω, HasDerivAt (fun r => S r i ω) (V t i ω) t)
    (hdX : ∀ t ω, HasDerivAt (fun r => X r ω) (Y t ω) t) (y : I → ℝ) (t : ℝ) :
    HasDerivAt (fun r => posterior ν (S r) y (X r))
      (posterior ν (S t) y (Y t) +
        (posterior ν (S t) y (X t * totalScore (S t) (V t) y) -
          posterior ν (S t) y (X t) * posterior ν (S t) y (totalScore (S t) (V t) y))) t := by
  have hz := (evidence_pos ν (fun i => (hS i).measurable t) y).ne'
  have h := (hasDerivAt_weighted hS hV hX hY hd hdX y t).div
    (hasDerivAt_evidence hS hV hd y t) hz
  unfold posterior
  convert h using 1
  field_simp
  ring

theorem hasDerivAt_log_marginal {A D : ℝ → I × Fin 2 → Ω → ℝ}
    (hA : ∀ i, Family ν (fun t => A t i)) (hD : ∀ i, Family ν (fun t => D t i))
    (hd : ∀ t i ω, HasDerivAt (fun r => A r i ω) (D t i ω) t)
    (y : I × Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun r => Real.log (marginal ν (A r) y))
      (posterior ν (A t) y (totalScore (A t) (D t) y)) t := by
  let c := ((2 * Real.pi) ^ Fintype.card I)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  have hp := (marginal_pos ν (fun i => (hA i).measurable t) y).ne'
  have h := ((hasDerivAt_evidence hA hD hd y t).const_mul c).log hp
  rw [mul_div_mul_left _ _ hc] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
