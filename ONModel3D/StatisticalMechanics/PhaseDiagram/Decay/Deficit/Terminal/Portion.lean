module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Relabel

/-! Actual ordinary and exceptional slots are contained in the regions of the
projected bound. Restrictions to smaller sets and arbitrary numbering preserve the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r : ℕ} {A C s w u : ℝ} {p t : ℤ} {D : Finset Site}
  {E F : (SpinConfiguration N → ℝ) → ℝ} {J : Type} [DecidableEq J]
  {T : Finset J} {X : J → Finset Site}

theorem core_forward : core D A R r p ⊆ ahead D A R r p := filter_subset _ _
theorem core_sub : core D A R r p ⊆ D := core_forward.trans (filter_subset _ _)
theorem outer_forward : outer D A R r p ⊆ ahead D A R r p := sdiff_subset

theorem portion_forward (a : J) : portion D A R r p T a ⊆ ahead D A R r p := by
  rw [portion]
  split_ifs
  · exact outer_forward
  · exact core_forward

theorem portion_fits (h : ∀ a, X a ⊆ portion D A R r p T a) : Fits D A R r p X T := by
  refine ⟨fun a => (h a).trans (portion_forward _),fun a ha => ?_⟩
  simpa only [portion,ite_eq_right ha] using h a

theorem Region.zone_mem (hh : Region s w A R r p) (a : J) :
    portion (slab s w R) A R r p T a ⊆ zone A R r p (a ∈ T) := by
  classical
  intro x hx
  have hx' := portion_forward _ hx
  have hgap := (mem_filter.mp hx').2.1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh.front hx'
  simp only [zone,mem_filter]
  refine ⟨mem_front₀.mpr ?_,h₃,h₄,hgap,?_⟩
  · omega
  · by_cases ha : a ∈ T
    · rw [portion,ite_eq_left ha] at hx
      rw [ite_eq_left ha]
      exact le_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hx',h⟩)
    · rw [portion,ite_eq_right ha] at hx
      rw [ite_eq_right ha]
      linarith [(mem_filter.mp hx).2,hh.length_one]

variable [Fintype J]

theorem Projected.le (hp : Projected i j ν A R r p C E F)
    (h₁ : 1 ≤ Fintype.card J) (h₂ : Fintype.card J ≤ 2*r)
    (hX : ∀ a, X a ⊆ zone A R r p (a ∈ T)) :
    rect X (fun x => F (shifted (state ν.toMeasure) (signalAt i j ν R)
      (fun y => E (signalAt i j ν R y)) x)) ≤
        (r:ℝ)^(0.30*Fintype.card J + 0.002*r + C*T.card) := by
  let e := (Fintype.equivFin J).symm
  let U := T.map e.symm.toEmbedding
  have he : ∀ a, a ∈ U ↔ e a ∈ T := by
    intro a
    obtain ⟨x,rfl⟩ := e.symm.surjective a
    simp [U]
  have hh := hp (Fintype.card J) h₁ h₂ U
  rw [show #U = #T from card_map _] at hh
  let Z := fun x : Fin (Fintype.card J) → Site => F
    (shifted (state ν.toMeasure) (signalAt i j ν R) (fun y => E (signalAt i j ν R y)) x)
  refine le_trans (le_of_eq (rect_equiv e (T := fun a => X (e a)) (g := Z)
    (fun _ => rfl) (fun x => congrArg F (shifted_equiv _ _ _ _ _).symm))) ?_
  exact (rect_mono (Y := fun a => zone A R r p (a ∈ U))
    (fun a => by rw [he]; exact hX _) Z).trans hh

theorem Distinct.le (hp : Distinct i j ν A R r p D C E F)
    (h₂ : Fintype.card J ≤ 2*r)
    (hX : ∀ a, X a ⊆ portion D A R r p T a)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (a : J) (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) :
    rect X (fun x => F (shifted (state ν.toMeasure) (signalAt i j ν R)
      (fun y => E (signalAt i j ν R y)) x)) ≤
        (r:ℝ)^(0.30*Fintype.card J + 0.002*r + C*(T.card+1)) * Real.sqrt u := by
  let e := (Fintype.equivFin J).symm
  let U := T.map e.symm.toEmbedding
  have he : ∀ a, a ∈ U ↔ e a ∈ T := by
    intro a
    obtain ⟨x,rfl⟩ := e.symm.surjective a
    simp [U]
  have h₁ : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨a⟩
  have hh := hp (Fintype.card J) h₁ h₂ U (fun a => X (e a))
    (fun a => by simpa only [portion,he] using hX (e a)) (e.symm a) t u hu hu'
    (by simpa only [e.apply_symm_apply] using hi)
  rw [show #U = #T from card_map _] at hh
  exact le_trans (le_of_eq (rect_equiv e (fun _ => rfl)
    (fun x => congrArg F (shifted_equiv _ _ _ _ _).symm))) hh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
