module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Adjoint

/-! The clock of a short segment of steps which read a slab face by face: the segment sees few
faces, or few phases of at most two faces. See the end of non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {S : Finset Site} {Ω : Type} [MeasurableSpace Ω] {K m R : ℕ} {P : Protocol ↥S K}
  {q : ↥S → Ω → ℝ} {μ : Measure Ω} {step : ↥S × Fin m ≃ Fin K} {Y τ γ c C : ℝ}

/-- The face and the phase of a step. -/
theorem time_step (x : ↥S) (t : Fin m) : time step (step (x, t)) = (x.val 0 : ℝ) + (t : ℝ) / m := by
  simp [time]

theorem time_mono (h : Faces P q μ step R Y τ γ c C) {i j : Fin K} (hij : i ≤ j) :
    time step i ≤ time step j := by
  obtain ⟨⟨x, s⟩, rfl⟩ := step.surjective i
  obtain ⟨⟨y, t⟩, rfl⟩ := step.surjective j
  have hm : (0:ℝ) < m := by exact_mod_cast h.positive
  rw [time_step, time_step]
  have hs : (s:ℝ) / m < 1 := (div_lt_one hm).mpr (by exact_mod_cast s.isLt)
  have ht : 0 ≤ (t:ℝ) / m := by positivity
  rcases lt_trichotomy (x.val 0) (y.val 0) with h1 | h1 | h1
  · have h2 : (x.val 0 : ℝ) + 1 ≤ y.val 0 := by exact_mod_cast h1
    linarith
  · rw [h1]
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ hm.le) _
    have h2 : ¬ t < s := fun h3 => (h.phase y x t s h1.symm h3).not_ge hij
    exact_mod_cast not_lt.mp h2
  · exact absurd hij (h.face y x t s h1).not_ge

/-- The phases of one site in a time interval of the length `d`. -/
theorem card_phase (h : Faces P q μ step R Y τ γ c C) {i₁ i₂ : Fin K} {d : ℝ}
    (hd : time step i₂ - time step i₁ ≤ d) (hd0 : 0 ≤ d) (x : ↥S) {J : Finset (Fin K)}
    (hJ : ∀ i ∈ J, i₁ ≤ i ∧ i ≤ i₂) (hx : ∀ i ∈ J, P.site i = x) :
    (#J : ℝ) ≤ m * d + 1 ∧ #J ≤ m := by
  classical
  have hm : (0:ℝ) < m := by exact_mod_cast h.positive
  have hsx (i : Fin K) (hi : i ∈ J) : (step.symm i).1 = x := by
    rw [← hx i hi, ← h.site (step.symm i).1 (step.symm i).2, Prod.mk.eta, Equiv.apply_symm_apply]
  let T := J.image fun i => (step.symm i).2
  have hT : #T = #J := Finset.card_image_of_injOn fun i hi j hj he => by
    refine step.symm.injective (Prod.ext ?_ he)
    rw [hsx i hi, hsx j hj]
  refine ⟨?_, hT ▸ (Finset.card_le_univ T).trans_eq (by simp)⟩
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have hTne : (T.image Fin.val).Nonempty := (hne.image _).image _
  set s := (T.image Fin.val).min' hTne
  set t := (T.image Fin.val).max' hTne
  have hsub : T.image Fin.val ⊆ Finset.Icc s t := fun a ha =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ a ha, Finset.le_max' _ a ha⟩
  have h1 : #J ≤ t + 1 - s := by
    rw [← hT, ← Finset.card_image_of_injective T Fin.val_injective, ← Nat.card_Icc]
    exact Finset.card_le_card hsub
  have hv (a : ℕ) (ha : a ∈ T.image Fin.val) : time step i₁ ≤ (x.val 0 : ℝ) + a / m ∧
      (x.val 0 : ℝ) + a / m ≤ time step i₂ := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    have h2 : time step i = (x.val 0 : ℝ) + ((step.symm i).2 : ℝ) / m := by
      rw [time, hsx i hi]
    rw [← h2]
    exact ⟨time_mono h (hJ i hi).1, time_mono h (hJ i hi).2⟩
  have h2 := (hv s (Finset.min'_mem _ hTne)).1
  have h3 := (hv t (Finset.max'_mem _ hTne)).2
  have h4 : ((t:ℝ) - s) / m ≤ d := by
    rw [sub_div]
    linarith
  rw [div_le_iff₀ hm] at h4
  have hst : s ≤ t := Finset.min'_le _ _ (Finset.max'_mem _ hTne)
  have h5 : (#J : ℝ) ≤ t + 1 - s := by
    have h6 : ((t + 1 - s : ℕ) : ℝ) = (t:ℝ) + 1 - s := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← h6]
    exact_mod_cast h1
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
