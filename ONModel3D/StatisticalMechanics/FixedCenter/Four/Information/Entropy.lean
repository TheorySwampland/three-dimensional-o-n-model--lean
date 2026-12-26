module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Entropy

/-! Relative entropy for finite auxiliary experiments. Reordering the experiments
does not affect their posterior gain or their relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel

open Moderate.Record

variable {Ω κ ι δ : Type} [TopologicalSpace Ω] [Fintype κ] [Fintype ι] [Fintype δ]
  (C : Channel Ω κ) (D : Channel Ω ι) (B : Channel Ω δ)
  (E : Expectation Ω) (F : Ω → ℝ)

theorem gain_equiv (e : κ ≃ ι) (hp : ∀ i, C.prob i = D.prob (e i)) :
    C.gain E F = D.gain E F := by
  apply Fintype.sum_equiv e
  intro i
  simp only [mass, lawAt, Expectation.tilt, hp i]

theorem entropy_equiv (e : κ ≃ ι) (hp : ∀ i, C.prob i = D.prob (e i))
    (hr : ∀ i, C.ref i = D.ref (e i)) : C.entropy E = D.entropy E := by
  apply Fintype.sum_equiv e
  intro i
  simp only [mass, hp i, hr i]

theorem gain_comm : (C.tensor D).gain E F = (D.tensor C).gain E F := by
  refine gain_equiv _ _ _ _ (Equiv.prodComm _ _) fun i => ?_
  funext x
  exact mul_comm _ _

theorem entropy_comm : (C.tensor D).entropy E = (D.tensor C).entropy E := by
  refine entropy_equiv _ _ _ (Equiv.prodComm _ _) (fun i => ?_) (fun i => mul_comm _ _)
  funext x
  exact mul_comm _ _

theorem gain_assoc :
    ((C.tensor D).tensor B).gain E F = (C.tensor (D.tensor B)).gain E F := by
  refine gain_equiv _ _ _ _ (Equiv.prodAssoc _ _ _) fun i => ?_
  funext x
  exact mul_assoc _ _ _

theorem entropy_assoc :
    ((C.tensor D).tensor B).entropy E = (C.tensor (D.tensor B)).entropy E := by
  refine entropy_equiv _ _ _ (Equiv.prodAssoc _ _ _) (fun i => ?_) (fun i => mul_assoc _ _ _)
  funext x
  exact mul_assoc _ _ _

theorem tensor_entropy :
    (C.tensor D).entropy E = C.entropy E + ∑ i, C.mass E i * D.entropy (C.lawAt E i) := by
  unfold entropy
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : ι) :
      (C.tensor D).mass E (i, j) * Real.log ((C.tensor D).mass E (i, j) / (C.tensor D).ref (i, j)) =
        C.mass E i * Real.log (C.mass E i / C.ref i) * D.mass (C.lawAt E i) j +
        C.mass E i * (D.mass (C.lawAt E i) j *
          Real.log (D.mass (C.lawAt E i) j / D.ref j)) := by
    rw [tensor_mass, show (C.tensor D).ref (i, j) = C.ref i * D.ref j from rfl,
      mul_div_mul_comm, Real.log_mul (div_pos (C.mass_pos E i) (C.ref_pos i)).ne'
        (div_pos (D.mass_pos _ j) (D.ref_pos j)).ne']
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, D.mass_sum, mul_one]

/-- A variational lower bound with test function of reference exponential moment at most one. -/
theorem variation {ψ : κ → ℝ} (h : ∑ i, C.ref i * Real.exp (ψ i) ≤ 1) :
    ∑ i, C.mass E i * ψ i ≤ C.entropy E := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    gibbs_le (y := ψ i) (C.mass_pos E i) (C.ref_pos i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, C.mass_sum, mul_one, one_mul] at hh
  unfold entropy
  linarith

theorem entropy_nonneg : 0 ≤ C.entropy E := by
  simpa using C.variation E (ψ := fun _ => 0) (by simp [C.ref_sum])

theorem trivial_tensor : ((trivial Ω).tensor C).entropy E = C.entropy E := by
  refine entropy_equiv _ _ _ (Equiv.punitProd κ) (fun i => ?_) (fun i => one_mul _)
  funext x
  exact one_mul _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel
end
