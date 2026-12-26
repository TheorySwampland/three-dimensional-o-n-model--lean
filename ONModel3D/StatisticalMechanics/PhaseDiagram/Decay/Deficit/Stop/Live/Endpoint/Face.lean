module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Margin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Time
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Size

/-! The step preceding the last sweep of the active face, onset/last.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Finset Ladder Report Endpoint


variable {K m R k : ℕ} {s w : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Protocol ↥(slab s w R) K} {q : ↥(slab s w R) → Ω → ℝ}
    {step : ↥(slab s w R) × Fin m ≃ Fin K} {Y τ γ c C : ℝ}

/-- If every required site has an unused report, keep this prefix. Otherwise
return to a prefix whose next report leaves every required site alive. -/
theorem before (h : Faces P q μ step R Y τ γ c C) (hm : 2 ≤ m) (hk : k < K) :
    (∀ x, Ahead P k x → count P.site x k < m) ∨
    ∃ j : Fin K, j.val < k ∧ k-j.val ≤ Fintype.card ↥(slab s w R) + 1 ∧
      ∀ x, Ahead P k x → count P.site x (j.val+1) < m := by
  classical
  by_cases ha : ∀ x, Ahead P k x → count P.site x k < m
  · exact .inl ha
  obtain ⟨y,hy⟩ := not_forall.mp ha
  obtain ⟨hy,hcount⟩ := not_imp.mp hy
  let t : Fin m := ⟨m-1,by omega⟩
  have ht : ∀ x, count P.site x K ≤ m := fun x => (count_faces h.site x).le
  have hy' : (step (y,t)).val < k :=
    lt_of_not_ge fun h' => hcount (Low.count_before h.site ht h')
  obtain ⟨x,hx,hfirst⟩ := exists_min_image (univ.filter (Ahead P k))
    (fun x => (step (x,t)).val) ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hl : (step (x,t)).val < k :=
    (hfirst y (mem_filter.mpr ⟨mem_univ _,hy⟩)).trans_lt hy'
  let u : Fin m := ⟨0,by omega⟩
  have h₀ : 0 < (step (x,t)).val :=
    (Nat.zero_le _).trans_lt (Fin.lt_def.mp (h.phase x x u t rfl (by
      change 0 < m-1
      omega)))
  let j : Fin K := ⟨(step (x,t)).val-1,by omega⟩
  have hj : j.val + 1 = (step (x,t)).val := Nat.sub_add_cancel h₀
  refine .inr ⟨j,by omega,?_,fun z hz => Low.count_before h.site ht
    (hj.trans_le (hfirst z (mem_filter.mpr ⟨mem_univ _,hz⟩)))⟩
  let i : Fin K := ⟨k-1,by omega⟩
  obtain ⟨⟨z,v⟩,hi⟩ := step.surjective i
  have he : (step (z,v)).val = k-1 := congrArg Fin.val hi
  have hxz := (mem_filter.mp hx).2 (step (z,v)) (by omega)
  rw [h.site] at hxz
  have hz : z.val 0 = x.val 0 := by
    refine hxz.eq_or_lt.resolve_right fun h' => ?_
    have h₁ := Fin.lt_def.mp (h.face z x v t h')
    omega
  have hv : v = t := by
    have hv₁ : v ≤ t := by change v.val ≤ m-1; omega
    refine hv₁.eq_or_lt.resolve_right fun h' => ?_
    have h₁ := Fin.lt_def.mp (h.phase z x v t hz h')
    omega
  subst v
  obtain ⟨start,hs,h₁,h₂,_⟩ := h.ordered.exists_start
  have h₃ : Cut.slabHeight z ≤ Cut.slabHeight x := Fin.le_def.mpr (Int.toNat_le_toNat hxz)
  have h₄ := (h₂ z x t h₃).trans (hs.before x t)
  have h₅ := h₁ z t
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
