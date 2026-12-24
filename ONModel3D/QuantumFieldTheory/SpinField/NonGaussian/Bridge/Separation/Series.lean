module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Cluster
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel

/-! The existing two-arrow XY series evaluated against any continuous
linear functional. Negative couplings remove the reserved bonds and
positive couplings restore them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY XY.Current

variable {β : ℝ} [IsBoundaryPhase β] {I E : Type} [Fintype E]

def character (p : Charge I) : C(I → Circle,ℝ) :=
  ⟨fun x => re (p x),continuous_re.comp (map_continuous p)⟩

def interaction (q : E → Charge I) (A : E → ℝ) : C(I → Circle,ℝ) :=
  ⟨angleWeight q A 1,continuous_angleWeight q A 1⟩

theorem expansion (q : E → Charge I) (A : E → ℝ) (p : Charge I)
    (T : C(I → Circle,ℝ) →L[ℝ] ℝ) :
    HasSum (fun m => Current.weight (rate A) m * T (character (p * monomial (direction q) m)))
      (T (character p * interaction q A)) := by
  let M := ContinuousLinearMap.mul ℝ C(I → Circle,ℂ) (complexTest p)
  let R := ContinuousLinearMap.compLeftContinuous ℝ (I → Circle) Complex.reCLM
  have he (r : Charge I) : R (M (complexTest r)) = character (p*r) := by
    ext x
    change (complexTest p x * complexTest r x).re = re ((p*r) x)
    rw [← complexTest_mul]
    rfl
  have hw : R (M (generating (direction q) (rate A))) = character p * interaction q A := by
    ext x
    change (complexTest p x * generating (direction q) (rate A) x).re =
      re (p x) * angleWeight q A 1 x
    rw [generating_angle,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  have h := (T.comp (R.comp M)).hasSum (generating_series (direction q) (rate A))
  simp only [ContinuousLinearMap.comp_apply,map_smul,smul_eq_mul,he,hw] at h
  exact h

def bond (L : Finset LatticeBond) (e : ↥L) : Charge Site :=
  evaluation e.val.1 / evaluation (target e.val)

abbrev Counts (L : Finset LatticeBond) := Arrow ↥L → ℕ

def sector (L : Finset LatticeBond) (m : Counts L) : Charge Site :=
  monomial (direction (bond L)) m

variable (β) in
def half (L : Finset LatticeBond) : ↥L → ℝ := fun _ => β / 2

variable (β) in
def factor {L : Finset LatticeBond} (m : Counts L) : ℝ :=
  Current.weight (rate (half β L)) m

theorem factor_pos {L : Finset LatticeBond} (m : Counts L) : 0 < factor β m := by
  have hb := Threshold.beta_pos (β := β)
  unfold factor Current.weight rate half
  exact Finset.prod_pos fun _ _ => by positivity

theorem abs_negative {L : Finset LatticeBond} (m : Counts L) :
    |Current.weight (rate (-half β L)) m| = factor β m := by
  have hb := Threshold.beta_pos (β := β)
  rw [factor,Current.weight,Current.weight,Finset.abs_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < (m a).factorial)]
  simp only [rate,Pi.neg_apply,neg_div,abs_neg,abs_of_pos (show 0 < half β L a.1 / 2
    from by unfold half; positivity)]

def field : C(SpinConfiguration 2,Site → Circle) :=
  ⟨fun σ x => point (σ x),continuous_pi fun x => point.continuous.comp (continuous_apply x)⟩

def law (ν : ProbabilityMeasure (SpinConfiguration 2)) : C(Site → Circle,ℝ) →L[ℝ] ℝ :=
  ReflectionKernel.functional ν.toMeasure 1 field

theorem law_apply (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : C(Site → Circle,ℝ)) :
    law ν F = ∫ σ, F (field σ) ∂ν.toMeasure := by
  change (∫ σ, (1:ℝ) * F (field σ) ∂ν.toMeasure) = _
  simp only [one_mul]

theorem law_charge (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge Site) :
    law ν (character p) = Dipole.corr ν p := by rw [law_apply]; rfl

variable (β) in
def weakened (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : Finset LatticeBond)
    (p : Charge Site) : ℝ := law ν (character p * interaction (bond L) (-half β L))

omit [IsBoundaryPhase β] in
theorem remove (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : Finset LatticeBond)
    (p : Charge Site) :
    HasSum (fun m => Current.weight (rate (-half β L)) m * Dipole.corr ν (p * sector L m))
      (weakened β ν L p) := by
  simp_rw [← law_charge]
  exact expansion (bond L) (-half β L) p (law ν)

omit [IsBoundaryPhase β] in
theorem return_bonds (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : Finset LatticeBond)
    (p : Charge Site) :
    HasSum (fun m => factor β m * weakened β ν L (p * sector L m)) (Dipole.corr ν p) := by
  let W := interaction (bond L) (-half β L)
  let T := (law ν).comp (ContinuousLinearMap.mul ℝ C(Site → Circle,ℝ) W)
  have he : W * interaction (bond L) (half β L) = 1 := by
    ext x
    simp only [W,interaction,ContinuousMap.mul_apply,ContinuousMap.coe_mk,angleWeight,
      Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,← Real.exp_add,neg_add_cancel,Real.exp_zero,
      ContinuousMap.one_apply]
  have h := expansion (bond L) (half β L) p T
  have ht (f) : T f = law ν (f * W) := congrArg (law ν) (mul_comm W f)
  simp only [ht,mul_assoc,mul_comm (interaction (bond L) (half β L)) W,he,mul_one,law_charge] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
