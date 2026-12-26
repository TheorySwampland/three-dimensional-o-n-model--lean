module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Survival
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Answer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Interval

/-! Before a positive-mass endpoint no earlier face can remain in the row. Conversely, a
row strictly beyond the mirror loses no mass over the test interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type}

variable {S : Finset Site} {P : Protocol ↥S K} {step : ↥S × Fin m ≃ Fin K}
  {𝒯 : Test i j ν R L J A P I}

theorem active_slot {V : Type} [DecidableEq V] {site : Fin K → V} {k : Fin K}
    {x : Fin r → V} {u : Fin (K+1)} (hu : k.val < u.val) (hx : mass site m x u ≠ 0)
    (a : Fin r) : count site (x a) k < m := by
  have h₁ : 0 < mass site m x u := lt_of_le_of_ne (mass_nonneg _ _) (Ne.symm hx)
  have h₂ : 0 < alive site m x k := by
    refine h₁.trans_le ?_
    apply le_trans _ (alive_anti x hu.le)
    rw [mass]
    split_ifs
    · exact sub_le_self _ (alive_nonneg _ _)
    · exact le_rfl
  by_contra h
  have h₃ : life site m (x a) k = 0 := ite_eq_right h
  exact h₂.ne' (prod_eq_zero (mem_univ a) h₃)

theorem ahead (h : Faces P (signal i j _) ν.toMeasure step R Y τ γ c C) {k : Fin K}
    {x : Fin r → ↥S} {u : Fin (K+1)} (hu : k.val < u.val) (hx : mass P.site m x u ≠ 0)
    (a : Fin r) : (P.site k).val 0 ≤ (x a).val 0 := by
  by_contra! ha
  have hh := active_slot hu hx a
  refine hh.ne ((full_iff.mpr ?_).trans (count_faces h.site _))
  intro l hl
  by_contra! hk
  have := Terminal.face_mono h (Fin.le_def.mpr hk)
  rw [hl] at this
  exact ha.not_ge this

theorem behind_survival (b : I) (x : Fin r → ↥S)
    (hx : Group A R (𝒯.mirror b) x) (hr : r < lastOrder A R)
    {k : ℕ} (hk : k ≤ (𝒯.stop b).val + 1) (hm : 0 < m) :
    alive P.site m x k = 1 := by
  refine prod_eq_one (fun a _ => ?_)
  have h₁ : count P.site (x a) k = 0 := by
    rw [count,card_eq_zero]
    refine eq_empty_of_forall_notMem fun l hl => ?_
    obtain ⟨hl,hx'⟩ := (mem_filter.mp hl).2
    have h₂ := 𝒯.behind b l (Fin.le_def.mpr (by omega))
    rw [hx'] at h₂
    exact (hx.2.1 hr a).not_ge h₂
  simp [life,h₁,hm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
