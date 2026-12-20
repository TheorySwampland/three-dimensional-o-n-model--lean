module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle

/-! The coordinates transverse to two distinguished spin axes. Both
the transverse projection and the uniform law on its closed unit ball
make sense also for an empty transverse index set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+}

abbrev Residual (i j : Fin N) := {k : Fin N // k ≠ i ∧ k ≠ j}
abbrev Transverse (i j : Fin N) := EuclideanSpace ℝ (Residual i j)
abbrev Disc (i j : Fin N) := ↥(Metric.closedBall (0 : Transverse i j) 1)

def discVolume (i j : Fin N) : Measure (Disc i j) := Measure.comap Subtype.val volume

def discLaw (i j : Fin N) : Measure (Disc i j) :=
  (volume (Metric.closedBall (0 : Transverse i j) 1))⁻¹ • discVolume i j

theorem volume_disc (i j : Fin N) :
    discVolume i j univ = volume (Metric.closedBall (0 : Transverse i j) 1) := by
  unfold discVolume
  rw [comap_subtypeVal_apply measurableSet_closedBall,Set.image_univ]
  congr 1
  ext x
  simp

instance (i j : Fin N) : IsProbabilityMeasure (discLaw i j) where
  measure_univ := by
    rw [discLaw,smul_apply,smul_eq_mul,volume_disc]
    exact ENNReal.inv_mul_cancel (Metric.measure_closedBall_pos _ _ one_pos).ne'
      measure_closedBall_lt_top.ne

def transverse (i j : Fin N) (x : SpinSpace N) : Transverse i j :=
  WithLp.toLp 2 (fun k : Residual i j => x k.val)

theorem continuous_transverse (i j : Fin N) : Continuous (transverse i j) :=
  (PiLp.continuous_toLp 2 (fun _ : Residual i j => ℝ)).comp
    (continuous_pi fun k => PiLp.continuous_apply 2 _ k.val)

theorem norm_transverse_le (i j : Fin N) (x : SpinSpace N) : ‖transverse i j x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  let S : Finset (Fin N) := {i,j}ᶜ
  have hs (k : Fin N) : k ∈ S ↔ k ≠ i ∧ k ≠ j := by simp [S]
  change (∑ k : Residual i j, ‖x k.val‖^2) ≤ ∑ k, ‖x k‖^2
  rw [← Finset.sum_subtype S hs (fun k => ‖x k‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

def spinProj (i j : Fin N) (s : Spin N) : Disc i j :=
  ⟨transverse i j s.val,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_transverse_le _ _ _).trans_eq (norm_eq_of_mem_sphere s)⟩

theorem continuous_spinProj (i j : Fin N) : Continuous (spinProj i j) :=
  ((continuous_transverse i j).comp continuous_subtypeVal).subtype_mk
    (fun s => (spinProj i j s).property)

@[simp] theorem spinProj_apply (i j : Fin N) (s : Spin N) (k : Residual i j) :
    (spinProj i j s).val k = s.val k.val := rfl

theorem sum_residual {i j : Fin N} (h : i ≠ j) (f : Fin N → ℝ) :
    ∑ k, f k = (∑ k : Residual i j, f k.val) + (f i + f j) := by
  have hs (k : Fin N) : k ∈ ({i,j} : Finset (Fin N))ᶜ ↔ k ≠ i ∧ k ≠ j := by simp
  rw [← Finset.sum_add_sum_compl ({i,j} : Finset (Fin N)) f,Finset.sum_pair h,
    Finset.sum_subtype _ hs,add_comm]

theorem inner_split {i j : Fin N} (h : i ≠ j) (s t : Spin N) :
    ⟪s.val,t.val⟫_ℝ = ⟪(spinProj i j s).val,(spinProj i j t).val⟫_ℝ +
      (coord i j s * conj (coord i j t)).re := by
  rw [PiLp.inner_apply,PiLp.inner_apply,sum_residual h]
  congr 1
  simp [coord,mul_comm]

theorem norm_coord_sq {i j : Fin N} (h : i ≠ j) (s : Spin N) :
    ‖coord i j s‖^2 = 1 - ‖(spinProj i j s).val‖^2 := by
  have hi := inner_split h s s
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
    Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re] at hi
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
