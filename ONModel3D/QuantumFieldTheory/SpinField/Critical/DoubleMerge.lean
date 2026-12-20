module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AngleMerge

/-! Two merges, with any choice of the distinguished axis. The
comparison uses only positive angles and stops before reaching an
axis. This gives a uniform bound for the monotone axial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Real Set
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable (e : Equiv.Perm (Fin 3)) {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}
  {r t u d s : ℝ}

theorem phaseTriple_swap (a b c : ℝ) :
    phaseTriple (e * Equiv.swap 1 2) a b c = phaseTriple e a c b := by
  apply frequency_ext (e * Equiv.swap 1 2) <;>
    simp only [phaseTriple,frequencyTriple_apply] <;>
    simp [Equiv.Perm.mul_apply,Equiv.swap_apply_def]

theorem phaseTriple_const (a : ℝ) : phaseTriple e a a a = fun _ => toPhase a := by
  apply frequency_ext e <;> simp [phaseTriple]

theorem RegularSpectrum.triple_le (h : RegularSpectrum ρ F) (ht : t ∈ Ioc (0:ℝ) 1)
    (hd : d ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1)
    (hut : u ≤ t) (hsd : s ≤ d) : F (phaseTriple e t d d) ≤ F (phaseTriple e u s s) := by
  apply h.antitone (phaseTriple_offAxes e ht hd hd) (phaseTriple_offAxes e hu hs hs)
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  fin_cases i <;> simp [phaseTriple,angleNorm_small ht,angleNorm_small hd,
    angleNorm_small hu,angleNorm_small hs,hut,hsd]

theorem RegularSpectrum.double_merge (h : RegularSpectrum ρ F)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (ht : t ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1) :
    F (phaseTriple e t d d) ≤ 4 * F (fun _ => toPhase (t/3)) := by
  let r := t/3
  let s := min (r/2) d
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨by unfold r; linarith [ht.1],by unfold r; linarith [ht.2]⟩
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by linarith [hr'.1]) hd.1,
    (min_le_right _ _).trans hd.2⟩
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith [hr'.1])
  have h3 : r+r+r ≤ 1 := by unfold r; linarith [ht.2]
  have h1 := h.merge e hρ hr hs hr' (by linarith [hr'.1] : r+r ≤ 1) hs'.1 hsr hsr
  have h2 := h.merge (e * Equiv.swap 1 2) hρ hr hs hs'
    (by linarith [hs'.1] : r+r-s+r ≤ 1) hs'.1 (by linarith) hsr
  rw [phaseTriple_const] at h1
  rw [phaseTriple_swap,phaseTriple_swap] at h2
  have hu : r+r-s+r-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hr'.1],by linarith [hs'.1]⟩
  have hl := h.triple_le e ht hd hu hs' (by unfold r; linarith [hs'.1]) (min_le_right _ _)
  change F (phaseTriple e t d d) ≤ 4 * F (fun _ => toPhase r)
  linarith only [h1,h2,hl]

theorem phaseTriple_ratio (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) (hrt : r ≤ t) (d : ℝ) :
    frequencyRatio (phaseTriple e r d d) (phaseTriple e t d d) = (t/r)^2 := by
  unfold frequencyRatio
  rw [← Equiv.prod_comp e,Fin.prod_univ_three]
  have h1 : angleRatio (toPhase d) (toPhase d) = 1 := angleRatio_one le_rfl
  simp [phaseTriple,h1]
  rw [angleRatio,angleNorm_small ht,angleNorm_small hr,max_eq_right ((one_le_div hr.1).mpr hrt)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
