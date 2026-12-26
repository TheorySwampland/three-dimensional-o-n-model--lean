module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Projected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Band

/-! A finite list of intervals covers all marked suborders through order six. A
relabeling can place any specified slot first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R k r : ℕ} {A u s w : ℝ} {p t : ℤ} {D : Finset Site}
  {J : Type} [Fintype J] [DecidableEq J] {W : Type}

/-- Mark slot zero of a full rectangle. -/
def firstBand (D : Finset Site) (k : ℕ) (t : ℤ) (u : ℝ) (R : ℕ) (a : Fin k) : Finset Site :=
  D.filter fun x => a.val = 0 → x 0 ∈ levels t u R

theorem firstBand_sub (a : Fin k) : firstBand D k t u R a ⊆ D := filter_subset _ _

theorem firstBand_mark (hk : 1 ≤ k) {x : Site} (hx : x ∈ firstBand D k t u R ⟨0,hk⟩) :
    x 0 ∈ levels t u R := (mem_filter.mp hx).2 rfl

theorem level_iff {x : ℤ} : x ∈ levels t u R ↔ t < x ∧ (x:ℝ) ≤ t + u*R := by
  refine ⟨fun h => ?_,fun h => level_mem h.1 h.2⟩
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
  have h₃ : x - t ≤ ⌊u*R⌋ := by omega
  refine ⟨h₁,?_⟩
  have h₄ := Int.le_floor.mp h₃
  rw [Int.cast_sub] at h₄
  linarith

theorem slab_band (x : ↥(slab s w R)) :
    0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ) :=
  ⟨(mem_slab.mp x.property).2.1,((mem_slab.mp x.property).1 0).2⟩

theorem all_levels {x : Site} (hx : x ∈ slab s w R) : x 0 ∈ levels 0 1 R := by
  refine level_mem (mem_slab.mp hx).2.1 ?_
  rw [Int.cast_zero,zero_add,one_mul]
  exact_mod_cast ((mem_slab.mp hx).1 0).2

theorem rect_mono {X Y : J → Finset W} (h : ∀ a, X a ⊆ Y a) (F : (J → W) → ℝ) :
    rect X F ≤ rect Y F := by
  refine Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _)
  exact fun _ hx => Fintype.mem_piFinset.mpr fun a => h a (Fintype.mem_piFinset.mp hx a)

theorem cover_first (hR : 1 ≤ R) (hu : 1/R ≤ u) (hu' : u ≤ 1) (a : J)
    (X : J → Finset Site) (hs : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (hi : ∀ x ∈ X a, x 0 ∈ levels t u R)
    (hk : k = Fintype.card J) :
    ∃ z : Cap.Index R, Cap.Index.width z ≤ 4*u ∧
      ∀ E : (SpinConfiguration N → ℝ) → ℝ,
      rect X (fun x => E (Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x)) ≤
        rect (firstBand (ahead (slab s w R) A R r p) k (Cap.Index.left z) (Cap.Index.width z) R)
          (fun x => E (appellAt i j ν R x)) := by
  obtain ⟨z,hz,hz'⟩ := Cap.Index.cover hR (slab_band (s := s) (w := w)) t u hu hu'
  refine ⟨z,hz',fun E => ?_⟩
  let e₀ : Fin k ≃ J := (Fintype.equivFinOfCardEq hk.symm).symm
  have hk₀ : 0 < k := by rw [hk]; exact Fintype.card_pos_iff.mpr ⟨a⟩
  let e : Fin k ≃ J := e₀.trans (Equiv.swap (e₀ ⟨0,hk₀⟩) a)
  have he : e ⟨0,hk₀⟩ = a := Equiv.swap_apply_left _ _
  have he' : rect X (fun x => E (Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x)) =
      rect (fun a => X (e a)) (fun x => E (appellAt i j ν R x)) := by
    refine rect_equiv e (fun _ => rfl) fun x => congrArg E ?_
    exact (funext (appell_equiv _ _ e x)).symm
  rw [he']
  refine rect_mono (fun b x hx => mem_filter.mpr ⟨hs _ hx,?_⟩) _
  intro hb
  have hb' : b = ⟨0,hk₀⟩ := Fin.ext hb
  rw [hb',he] at hx
  exact level_iff.mpr (hz (a := ⟨x,(mem_filter.mp (hs _ hx)).1⟩) (level_iff.mp (hi _ hx)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
