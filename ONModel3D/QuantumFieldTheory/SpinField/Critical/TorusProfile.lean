module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DoubleMerge

/-! Realise each monotone limit towards an axis by a supremum over
positive transverse angles. The same bound holds for all choices of
the axis, so a single profile controls every octant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

structure TorusProfile (F : FrequencyTorus → ℝ) (A : ℝ → ℝ) : Prop where
  nonneg : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ A t
  decreasing : AntitoneOn A (Ioc 0 1)
  weighted : MonotoneOn (fun t => t^2 * A t) (Ioc 0 1)
  upper : ∀ p ∈ offAxes, ∀ t ∈ Ioc (0:ℝ) 1, (∃ i, t ≤ angleNorm (p i)) → F p ≤ A t
  lower : ∀ p ∈ offAxes, ∀ t ∈ Ioc (0:ℝ) 1, (∀ i, angleNorm (p i) ≤ t/3) → A t ≤ 4 * F p

def axialValues (F : FrequencyTorus → ℝ) (t : ℝ) : Set ℝ :=
  {x | ∃ (e : Equiv.Perm (Fin 3)) (d : ℝ), d ∈ Ioc (0:ℝ) 1 ∧ x = F (phaseTriple e t d d)}

def axisSup (F : FrequencyTorus → ℝ) (t : ℝ) := sSup (axialValues F t)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}

theorem axialValues_nonempty (F : FrequencyTorus → ℝ) (t : ℝ) : (axialValues F t).Nonempty :=
  ⟨_,1,1,⟨zero_lt_one,le_rfl⟩,rfl⟩

theorem RegularSpectrum.axis_upper (h : RegularSpectrum ρ F) {p : FrequencyTorus}
    (hp : p ∈ offAxes) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hb : BddAbove (axialValues F t))
    (hi : ∃ i, t ≤ angleNorm (p i)) : F p ≤ axisSup F t := by
  obtain ⟨i,hi⟩ := hi
  let e := Equiv.swap 0 i
  let d := min 1 (min (angleNorm (p (e 1))) (angleNorm (p (e 2))))
  have hd : d ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one
    (lt_min (angleNorm_pos (hp _)) (angleNorm_pos (hp _))),min_le_left _ _⟩
  refine (h.antitone hp (phaseTriple_offAxes e ht hd hd) ?_).trans
    (le_csSup hb ⟨e,d,hd,rfl⟩)
  intro j
  obtain ⟨j,rfl⟩ := e.surjective j
  fin_cases j <;> simp [phaseTriple,angleNorm_small ht,angleNorm_small hd]
  · simpa [e] using hi
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem RegularSpectrum.torusProfile (h : RegularSpectrum ρ F)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) : TorusProfile F (axisSup F) := by
  have hbound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      4 * F (fun _ => toPhase (t/3)) ∈ upperBounds (axialValues F t) := by
    rintro _ ⟨e,d,hd,rfl⟩
    exact h.double_merge e hρ hr hs ht hd
  have hb (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : BddAbove (axialValues F t) := ⟨_,hbound t ht⟩
  have hu (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (e : Equiv.Perm (Fin 3))
      (d : ℝ) (hd : d ∈ Ioc (0:ℝ) 1) : F (phaseTriple e t d d) ≤ axisSup F t :=
    le_csSup (hb t ht) ⟨e,d,hd,rfl⟩
  refine ⟨fun t ht => (h.nonneg _).trans (hu t ht 1 t ht),?_,?_,
    fun _ hp t ht => h.axis_upper hp ht (hb t ht),?_⟩
  · intro r hr' t ht hrt
    refine csSup_le (axialValues_nonempty F t) ?_
    rintro _ ⟨e,d,hd,rfl⟩
    exact (h.triple_le e ht hd hr' hd hrt le_rfl).trans (hu r hr' e d hd)
  · intro r hr' t ht hrt
    dsimp only
    rw [mul_comm (r^2)]
    refine (le_div_iff₀ (pow_pos hr'.1 2)).mp (csSup_le (axialValues_nonempty F r) ?_)
    rintro _ ⟨e,d,hd,rfl⟩
    have he := h.compare (phaseTriple_offAxes e hr' hd hd) (phaseTriple_offAxes e ht hd hd)
    rw [phaseTriple_ratio e hr' ht hrt,div_pow] at he
    rw [mul_comm (t^2),mul_div_assoc]
    exact he.trans (mul_le_mul_of_nonneg_right (hu t ht e d hd) (by positivity))
  · intro p hp t ht hle
    have ht' : t/3 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h0 : (fun _ : Fin 3 => toPhase (t/3)) ∈ offAxes := fun _ => toPhase_ne_zero ht'
    refine (csSup_le (axialValues_nonempty F t) (hbound t ht)).trans
      (mul_le_mul_of_nonneg_left (h.antitone h0 hp ?_) (by norm_num))
    intro i
    exact (hle i).trans_eq (angleNorm_small ht').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
