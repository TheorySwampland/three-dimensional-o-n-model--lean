module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Law

/-! The codes of all holes recover the codes of a two-hole chart almost everywhere. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records)

variable {ι : Type} {μ : FieldLaw 2} {h : ι → Set ℂ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}

/-- The data of a change of records do not use the measures of the charts. -/
@[expose] def recast {I C X I' C' X' : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace C'] [MeasurableSpace X'] {q : Chart I C X} {q' : Chart I' C' X'} {N : I → Set I'}
    (r : Records q q' N) (p : Chart I C X) (p' : Chart I' C' X') : Records p p' N :=
  ⟨r.base,r.slot,r.measurable_base,r.measurable_slot⟩

@[simp] theorem recast_map {I C X I' C' X' : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace C'] [MeasurableSpace X'] {q : Chart I C X} {q' : Chart I' C' X'} {N : I → Set I'}
    (r : Records q q' N) (p : Chart I C X) (p' : Chart I' C' X') : (recast r p p').map = r.map := rfl

/-- Exteriors of single holes cover the exterior of one hole by the others. -/
theorem outside_cover [Finite ι] [Nontrivial ι]
    (hdis : Pairwise fun i k => Disjoint (closure (h i)) (closure (h k))) (i : ι) :
    (closure (h i))ᶜ ⊆ ⋃ k, ⋃ _ : k ≠ i, (closure (others h k))ᶜ := by
  classical
  have hcl (k : ι) : closure (others h k) = ⋃ l, ⋃ _ : l ≠ k, closure (h l) := by
    rw [others,closure_iUnion_of_finite]
    exact iUnion_congr fun l => closure_iUnion_of_finite _
  intro w hw
  by_cases hk : ∃ k, w ∈ closure (h k)
  · obtain ⟨k,hk⟩ := hk
    have hki : k ≠ i := fun he => hw (he ▸ hk)
    refine mem_iUnion₂.mpr ⟨k,hki,fun hn => ?_⟩
    rw [hcl] at hn
    obtain ⟨l,hl,hn⟩ := mem_iUnion₂.mp hn
    exact disjoint_left.mp (hdis hl) hn hk
  · obtain ⟨k,hki⟩ := exists_ne i
    refine mem_iUnion₂.mpr ⟨k,hki,fun hn => ?_⟩
    rw [hcl] at hn
    obtain ⟨l,_,hn⟩ := mem_iUnion₂.mp hn
    exact hk ⟨l,hn⟩

variable [DecidableEq ι]

/-- The first side is read from the chosen slot and the second from the others. -/
@[expose] def blocks (i : ι) : Fin 2 → Set ι := ![{i},{i}ᶜ]

theorem exists_inverse [Fintype ι] [Nontrivial ι] (s : Sector Ω M D j)
    (hdis : Pairwise fun i k => Disjoint (closure (h i)) (closure (h k)))
    {i : ι} (P : Pairing Ω M D j (h i) (others h i)) (K : Codes μ h) (q : Chart ι Code Code) :
    ∃ r' : Records P.q q (blocks i), P.record.c =ᵐ[μ.toMeasure] r'.base ∘ K.c ∧
      P.record.read =ᵐ[μ.toMeasure] r'.map ∘ K.read := by
  refine Frame.exists_records s P.record.codes K P.q q (blocks i) ?_ fun m => ?_
  · rw [union_pair,union_others]
  · fin_cases m
    · refine ⟨{i},Finset.singleton_nonempty _,by simp [blocks],?_⟩
      change (closure (others ![h i,others h i] 0))ᶜ ⊆ _
      rw [others_zero]
      simp
    · obtain ⟨k,hk⟩ := exists_ne i
      refine ⟨Finset.univ.erase i,⟨k,Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩⟩,?_,?_⟩
      · intro l hl
        exact (Finset.mem_erase.mp (Finset.mem_coe.mp hl)).1
      · change (closure (others ![h i,others h i] 1))ᶜ ⊆ _
        rw [others_one]
        refine (outside_cover hdis i).trans (iUnion_mono fun l => iUnion_mono' fun hl => ?_)
        exact ⟨Finset.mem_erase.mpr ⟨hl,Finset.mem_univ l⟩,Subset.rfl⟩

private theorem side_ae {P : Chart (Fin 2) Code Code} (m : Fin 2) {T : Set (Code × Code)}
    (hT : MeasurableSet T) (h : ∀ᵐ w ∂P.base.compProd (P.slot m), w ∈ T) :
    ∀ᵐ z ∂P.law, (z.1,z.2 m) ∈ T := by
  have hm : MeasurableSet {z : Code × (Fin 2 → Code) | (z.1,z.2 m) ∈ T} :=
    (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd)) hT
  rw [P.law_ae hm]
  filter_upwards [(Measure.ae_compProd_iff hT).mp h] with c hc
  exact (measurePreserving_eval (fun i => P.slot i c) m).quasiMeasurePreserving.ae hc

/-- The two changes of codes are inverse almost everywhere for the two-hole law. -/
theorem inverse_ae {i : ι} (P : Pairing Ω M D j (h i) (others h i)) (K : Codes μ h)
    {q p : Chart ι Code Code} (r : Records q P.q (sides i)) (r' : Records P.q p (blocks i))
    (hr : K.read =ᵐ[μ.toMeasure] r.map ∘ P.record.read)
    (hr' : P.record.read =ᵐ[μ.toMeasure] r'.map ∘ K.read) :
    ∀ᵐ z ∂P.q.law, r'.map (r.map z) = z := by
  have hslot (m : Fin 2) : Measurable (fun w : Code × Code =>
      (r'.base (r.base w.1),r'.slot m (r.base w.1) (fun k => r.slot k.val w.1 (fun _ => w.2)))) :=
    ((r'.measurable_base.comp r.measurable_base).comp measurable_fst).prodMk
      ((r'.measurable_slot m).comp ((r.measurable_base.comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun k => (r.measurable_slot k.val).comp
          (measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => measurable_snd)))))
  have hmap (z : Code × (Fin 2 → Code)) (m : Fin 2) (hm : ∀ k ∈ blocks i m, (if k = i then (0 : Fin 2) else 1) = m) :
      ((r'.map (r.map z)).1,(r'.map (r.map z)).2 m) =
        (r'.base (r.base z.1),r'.slot m (r.base z.1) (fun k => r.slot k.val z.1 (fun _ => z.2 m))) := by
    refine Prod.ext rfl ?_
    change r'.slot m (r.base z.1) (fun k => r.slot k.val z.1 (fun l => z.2 l.val)) = _
    congr 1
    funext k
    congr 1
    funext l
    have hl : l.val = if k.val = i then 0 else 1 := l.property
    rw [hl,hm k.val k.property]
  have hblock (m : Fin 2) : ∀ k ∈ blocks i m, (if k = i then (0 : Fin 2) else 1) = m := by
    intro k hk
    fin_cases m
    · have hk' : k = i := hk
      simp [hk']
    · have hk' : k ≠ i := hk
      simp [hk']
  have hside (m : Fin 2) : ∀ᵐ z ∂P.q.law, ((r'.map (r.map z)).1,(r'.map (r.map z)).2 m) = (z.1,z.2 m) := by
    have ht : MeasurableSet {w : Code × Code | (r'.base (r.base w.1),
        r'.slot m (r.base w.1) (fun k => r.slot k.val w.1 (fun _ => w.2))) = w} :=
      measurableSet_eq_fun (hslot m) measurable_id
    refine (side_ae m ht ?_).mono fun z hz => (hmap z m (hblock m)).trans hz
    rw [P.record.joint m]
    refine (ae_map_iff (P.record.codes.measurable_common.prodMk
      (P.record.codes.measurable_slot m)).aemeasurable ht).mpr ?_
    filter_upwards [hr,hr'] with φ h₁ h₂
    have he : r'.map (r.map (P.record.read φ)) = P.record.read φ := by
      change _ = r'.map (K.read φ) at h₂
      change K.read φ = r.map (P.record.read φ) at h₁
      rw [← h₁]
      exact h₂.symm
    have hh := (hmap (P.record.read φ) m (hblock m)).symm
    rw [he] at hh
    exact hh
  filter_upwards [hside 0,hside 1] with z h₀ h₁
  refine Prod.ext (congrArg (fun p : Code × Code => p.1) h₀) (funext fun m => ?_)
  fin_cases m
  · exact congrArg (fun p : Code × Code => p.2) h₀
  · exact congrArg (fun p : Code × Code => p.2) h₁

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
