module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Time
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Phase
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Slab

/-! The order of a slab protocol supplies the common start of each face and phase, with a
number of reports per phase bounded by the volume independently of the phase subdivision.
See slow/triangle.md and positive/pinch.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory Finset

namespace Ladder.Cut

variable {K m R : ℕ} {V : Type} [Fintype V] {step : V × Fin m ≃ Fin K} {H : V → Fin (R+1)}

omit [Fintype V] in
theorem Ordered.height (h : Ordered step H) {x y : V} {u v : Fin m}
    (h1 : step (x,u) ≤ step (y,v)) : H x ≤ H y := by
  simpa only [Equiv.symm_apply_apply] using h.face _ _ h1

omit [Fintype V] in
theorem Ordered.same_phase (h : Ordered step H) {x y : V} {u v : Fin m}
    (h1 : step (x,u) ≤ step (y,v)) (h2 : H x = H y) : u ≤ v := by
  have h3 := h.phase _ _ h1
  simp only [Equiv.symm_apply_apply] at h3
  exact h3 h2

/-- The same start for all sites of one face in the same phase. -/
theorem Ordered.exists_start (h : Ordered step H) :
    ∃ start : V → Fin m → ℕ, Low.Sweep step start ∧
      (∀ x u, (step (x,u)).val < start x u + Fintype.card V) ∧
      (∀ x y u, H x ≤ H y → start x u ≤ start y u) ∧
      ∀ x y u v, step (x,u) ≤ step (y,v) → start x u ≤ start y u := by
  have seed (x : V) (u : Fin m) : ∃ y, H y = H x ∧ ∀ z, H z = H x → step (y,u) ≤ step (z,u) := by
    obtain ⟨y,hy,h1⟩ := exists_min_image (univ.filter fun z => H z = H x) (fun z => step (z,u))
      ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact ⟨y,(mem_filter.mp hy).2,fun z hz => h1 z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  choose first he hmin using seed
  let start (x : V) (u : Fin m) := (step (first x u,u)).val
  have hb (x : V) (u : Fin m) : start x u ≤ (step (x,u)).val := hmin x u x rfl
  have mono (x y : V) (u : Fin m) (hxy : H x ≤ H y) : start x u ≤ start y u := by
    rcases hxy.eq_or_lt with h1 | h1
    · exact hmin x u (first y u) ((he y u).trans h1.symm)
    · by_contra! h2
      have h3 := h.height (show step (first y u,u) ≤ step (first x u,u) from h2.le)
      rw [he,he] at h3
      exact h1.not_ge h3
  have mono' (x y : V) (u v : Fin m) (hxy : step (x,u) ≤ step (y,v)) :
      start x u ≤ start y u := mono x y u (h.height hxy)
  refine ⟨start,⟨hb,fun x u y t h1 => mono' x y u t (h1.le.trans (hb _ _))⟩,?_,mono,mono'⟩
  intro x u
  have h1 : Icc (start x u) (step (x,u)).val ⊆ univ.image (fun z => (step (z,u)).val) := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    obtain ⟨⟨z,t⟩,hz⟩ := step.surjective ⟨j,hj2.trans_lt (step (x,u)).isLt⟩
    have heq : (step (z,t)).val = j := congrArg Fin.val hz
    have h2 : step (first x u,u) ≤ step (z,t) := Fin.mk_le_mk.mp (by
      change start x u ≤ (step (z,t)).val; rwa [heq])
    have h3 : step (z,t) ≤ step (x,u) := show (step (z,t)).val ≤ _ by rwa [heq]
    have h4 : H z = H x := le_antisymm (h.height h3) ((he x u).ge.trans (h.height h2))
    have h5 : t = u := le_antisymm (h.same_phase h3 h4) (h.same_phase h2 ((he x u).trans h4.symm))
    subst t
    exact mem_image.mpr ⟨z,mem_univ _,heq⟩
  have h2 := (card_le_card h1).trans card_image_le
  rw [Nat.card_Icc, card_univ] at h2
  omega

/-- The slab heights used by the initial estimate. -/
def slabHeight {s w : ℝ} {R : ℕ} (x : ↥(slab s w R)) : Fin (R+1) :=
  ⟨(x.val 0).toNat, by have h := ((mem_slab.mp x.property).1 0).2; omega⟩

theorem slabHeight_val {s w : ℝ} {R : ℕ} (x : ↥(slab s w R)) :
    (slabHeight x).val = (x.val 0).toNat := rfl

end Ladder.Cut

namespace Report.Faces

open Ladder

variable {K m R : ℕ} {s w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Protocol ↥(slab s w R) K}
  {q : ↥(slab s w R) → Ω → ℝ} {μ : Measure Ω} {step : ↥(slab s w R) × Fin m ≃ Fin K}
  {Y τ γ c C : ℝ}

theorem ordered (h : Faces P q μ step R Y τ γ c C) : Cut.Ordered step Cut.slabHeight := by
  refine ⟨fun i j hij => ?_,fun i j hij he => ?_⟩
  · obtain ⟨⟨x,u⟩,rfl⟩ := step.surjective i
    obtain ⟨⟨y,v⟩,rfl⟩ := step.surjective j
    simp only [Equiv.symm_apply_apply]
    have h1 : x.val 0 ≤ y.val 0 := le_of_not_gt fun h1 => hij.not_gt (h.face y x v u h1)
    exact Int.toNat_le_toNat h1
  · obtain ⟨⟨x,u⟩,rfl⟩ := step.surjective i
    obtain ⟨⟨y,v⟩,rfl⟩ := step.surjective j
    simp only [Equiv.symm_apply_apply] at he ⊢
    have h1 := (mem_slab.mp x.property).2.1
    have h2 := (mem_slab.mp y.property).2.1
    have h3 : (x.val 0).toNat = (y.val 0).toNat := congrArg Fin.val he
    exact le_of_not_gt fun h4 => hij.not_gt (h.phase y x v u (by omega) h4)

end Report.Faces

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
