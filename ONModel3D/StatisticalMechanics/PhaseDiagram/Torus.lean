module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Period

/-! Finite periodic O(N) laws. We keep the quotient map from the lattice
explicit so that every local chart can be checked independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {T : Type}

abbrev spinProduct (N : ℕ+) (T : Type) [Fintype T] : Measure (T → Spin N) :=
  Measure.pi fun _ => sphereLaw N

theorem integral_spinProduct_reindex {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (F : (A → Spin N) → ℝ) :
    (∫ η, F (η ∘ e) ∂spinProduct N B) = ∫ η, F η ∂spinProduct N A := by
  have h := measurePreserving_piCongrLeft (fun _ : A => sphereLaw N) e.symm
  refine Eq.trans ?_ (h.integral_comp' F)
  apply integral_congr_ae
  filter_upwards with η
  apply congrArg F
  funext a
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin N)
    e.symm η (e a)).symm

variable [AddCommGroup T] [Fintype T]

def torusEnergy (p : Site →+ T) (η : PeriodicConfig N T) : ℝ :=
  ∑ t, ∑ i : Fin 3, ⟪(η t).val,(η (t + p (Pi.single i 1))).val⟫_ℝ

theorem continuous_torusEnergy (N : ℕ+) (p : Site →+ T) :
    Continuous (torusEnergy (N := N) p) :=
  continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun i _ =>
    (continuous_subtypeVal.comp (continuous_apply t)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply (t + p (Pi.single i 1))))

def torusWeight (β : ℝ) (p : Site →+ T) (η : PeriodicConfig N T) : ℝ :=
  Real.exp (β * torusEnergy p η)

theorem continuous_torusWeight (N : ℕ+) (β : ℝ) (p : Site →+ T) :
    Continuous (torusWeight (N := N) β p) :=
  (continuous_const.mul (continuous_torusEnergy N p)).rexp

theorem integrable_torusWeight (N : ℕ+) (β : ℝ) (p : Site →+ T) :
    Integrable (torusWeight β p) (spinProduct N T) :=
  (continuous_torusWeight N β p).integrable_of_hasCompactSupport (.of_compactSpace _)

def torusPartition (N : ℕ+) (β : ℝ) (p : Site →+ T) : ℝ :=
  ∫ η, torusWeight β p η ∂spinProduct N T

theorem torusPartition_pos (N : ℕ+) (β : ℝ) (p : Site →+ T) :
    0 < torusPartition N β p := integral_exp_pos (integrable_torusWeight N β p)

def torusLaw (N : ℕ+) (β : ℝ) (p : Site →+ T) : ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(spinProduct N T).withDensity fun η =>
      ENNReal.ofReal (torusWeight β p η / torusPartition N β p),by
    constructor
    have hz := torusPartition_pos N β p
    have hn : 0 ≤ᵐ[spinProduct N T] fun η => torusWeight β p η / torusPartition N β p :=
      Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le hz.le
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_torusWeight N β p).div_const _) hn,
      integral_div]
    change ENNReal.ofReal (torusPartition N β p / torusPartition N β p) = 1
    rw [div_self hz.ne', ENNReal.ofReal_one]⟩

theorem integral_torusLaw (β : ℝ) (p : Site →+ T) (F : PeriodicConfig N T → ℝ) :
    (∫ η, F η ∂(torusLaw N β p).toMeasure) =
      (∫ η, F η * torusWeight β p η ∂spinProduct N T) / torusPartition N β p := by
  let z := torusPartition N β p
  have hm := ((continuous_torusWeight N β p).div_const z).measurable.ennreal_ofReal
  change (∫ η, F η ∂(spinProduct N T).withDensity
    (fun η => ENNReal.ofReal (torusWeight β p η / z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards with η
  have hw : 0 < torusWeight β p η := Real.exp_pos _
  rw [ENNReal.toReal_ofReal (div_pos hw (torusPartition_pos N β p)).le,
    smul_eq_mul, mul_comm, mul_div_assoc]

theorem torusEnergy_shift (p : Site →+ T) (a : T) (η : PeriodicConfig N T) :
    torusEnergy p (torusShift a η) = torusEnergy p η := by
  unfold torusEnergy torusShift
  simp only [← add_assoc]
  exact Equiv.sum_comp (Equiv.addLeft a)
    (fun t => ∑ i : Fin 3, ⟪(η t).val,(η (t + p (Pi.single i 1))).val⟫_ℝ)

theorem torusWeight_shift (β : ℝ) (p : Site →+ T) (a : T) (η : PeriodicConfig N T) :
    torusWeight β p (torusShift a η) = torusWeight β p η := by
  rw [torusWeight,torusEnergy_shift]
  rfl

theorem stationary_torusLaw (N : ℕ+) (β : ℝ) (p : Site →+ T) :
    StationaryPeriod (torusLaw N β p) := by
  intro a
  refine ⟨(continuous_torusShift N a).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_torusShift N a).measurable.aemeasurable
    F.continuous.aestronglyMeasurable,integral_torusLaw,integral_torusLaw]
  have he := integral_spinProduct_reindex (Equiv.addLeft a)
    (fun η : PeriodicConfig N T => F η * torusWeight β p η)
  have hh (η : PeriodicConfig N T) : η ∘ Equiv.addLeft a = torusShift a η := rfl
  simp only [hh,torusWeight_shift] at he
  rw [he]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
