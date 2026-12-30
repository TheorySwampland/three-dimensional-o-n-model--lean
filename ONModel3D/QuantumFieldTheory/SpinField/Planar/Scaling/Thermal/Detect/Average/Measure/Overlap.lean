module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Measure.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Measure.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density

/-! Thermal panels with new labels that can coincide with earlier reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Measurable

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Shell
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report

variable {T : Type} [MeasurableSpace T] {v : T → Site → ℝ} {ν : Channel.State}
    {U J P W : Finset Site} {D : Finset White.Tag} {A : Finset Magnetic.Tag}

/-- The moving labels are always new. -/
theorem integrable_new (hν : ResamplesWindow β U ν) (X : ℝ) (hp : P ⊆ U) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (hw : W ⊆ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hn : ∀ t, ∀ z ∈ W, (z,v t z) ∉ D) (hv : ∀ z ∈ W, Measurable fun t => v t z)
    (κ : Measure T) [IsFiniteMeasure κ] :
    Integrable (fun t : T => cmi (Magnetic.H ν X) (Magnetic.old (truth P))
      (Magnetic.old (White.labels J (D ∪ tags W (v t)))) (Magnetic.fresh A)) κ := by
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (D.image Prod.snd)
  have hc' : ∀ j ∈ D, j.2 ≠ c := fun j hj e => hc (mem_image.mpr ⟨j,hj,e⟩)
  have hd' (t : T) : ∀ j ∈ D ∪ tags W (v t), j.1 ∈ U := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact hd j h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact hw hz
  let G (t : T) := ∫ p, gain β ν X U J P (D ∪ tags W (v t)) A (Measurable.fixed D c p) *
    Trial.Magnetic.density β ν X U (J ∪ P) (D ∪ tags W (v t)) A (Measurable.fixed D c p) ∂Magnetic.base
  have hG : StronglyMeasurable G := by
    have h (J' : Finset Site) (A' : Finset Magnetic.Tag) :=
      measurable_fixed_density (β := β) (c := c) ν X U J' A' hn hv
    exact ((((h (J ∪ P) A).div (h (J ∪ P) ∅)).div ((h J A).div (h J ∅))).log.mul
      (h (J ∪ P) A)).stronglyMeasurable.integral_prod_right'
  have he (t : T) : cmi (Magnetic.H ν X) (Magnetic.old (truth P))
      (Magnetic.old (White.labels J (D ∪ tags W (v t)))) (Magnetic.fresh A) = G t := by
    have hm : Measurable (gain β ν X U J P (D ∪ tags W (v t)) A) :=
      (((Trial.Magnetic.measurable_density ..).div (Trial.Magnetic.measurable_density ..)).div
        ((Trial.Magnetic.measurable_density ..).div (Trial.Magnetic.measurable_density ..))).log
    have ho := gain_on (β := β) (ν := ν) (J := J) (P := P) X (hd' t) ha
    have hf := (Trial.Magnetic.law_density X hν (union_subset hj hp) (hd' t) ha
      (Subset.refl A)).formula _ hm (Magnetic.on_iff.mp ho)
    simp only [Real.exp_log (Trial.Magnetic.density_pos ..)] at hf
    rw [cmi_windows hν X hp hj (hd' t) ha,hf]
    exact integral_fixed hc' (hn t) (hm.mul (Trial.Magnetic.measurable_density ..))
      fun p q h₁ h₂ h₃ => congrArg₂ (· * ·) (ho p q h₁ h₂ h₃)
        (Trial.Magnetic.density_on ν X (J ∪ P) (hd' t) ha p q h₁ h₂ h₃)
  refine Integrable.of_bound (C := 2 * (A.card * Real.log 2))
    (hG.aestronglyMeasurable.congr (.of_forall fun t => (he t).symm)) (.of_forall fun t => ?_)
  rw [cmi_windows hν X hp hj (hd' t) ha]
  refine (norm_integral_le_of_norm_le_const (.of_forall fun p =>
    (Real.norm_eq_abs _).trans_le (gain_bound ..))).trans_eq ?_
  rw [probReal_univ,mul_one]

/-- Any measurable motion of the precisions on W and any old record L in U,
without a condition on the white labels of L. -/
theorem integrable_record (hν : ResamplesWindow β U ν) (X : ℝ) {L : Finset Label}
    (hp : P ⊆ U) (hl : sites L ⊆ U) (hw : W ⊆ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hv : ∀ z ∈ W, Measurable fun t => v t z) (κ : Measure T) [IsFiniteMeasure κ] :
    Integrable (fun t : T => cmi (Magnetic.H ν X) (Magnetic.old (truth P))
      (Magnetic.old (L ∪ (Panel.mk W (v t)).read)) (Magnetic.fresh A)) κ := by
  let D := L.toRight
  have hs (l : Label) (h : l ∈ L) : Sum.elim id Prod.fst l ∈ U := hl (mem_image_of_mem _ h)
  have hj : L.toLeft ⊆ U := fun x hx => hs (.inl x) (mem_toLeft.mp hx)
  have hd : ∀ j ∈ D, j.1 ∈ U := fun j hx => hs (.inr j) (mem_toRight.mp hx)
  have he (t : T) : L ∪ (Panel.mk W (v t)).read = White.labels L.toLeft (D ∪ tags W (v t)) := by
    have h : White.labels L.toLeft L.toRight = L := Shell.labels_eq L
    conv_lhs => rw [← h]
    rw [White.labels,White.labels,image_union,union_assoc,tags,image_image]
    rfl
  simp only [he]
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (D.image Prod.snd)
  have hc' (z : Site) : (z,c) ∉ D := fun h => hc (mem_image.mpr ⟨_,h,rfl⟩)
  let met (t : T) : Finset Site := W.filter fun z => (z,v t z) ∈ D
  let u (t : T) (z : Site) : ℝ := if (z,v t z) ∈ D then c else v t z
  have hb (z : Site) (hz : z ∈ W) : MeasurableSet {t | (z,v t z) ∈ D} :=
    ((measurable_const.prodMk (hv z hz) : Measurable fun t => ((z,v t z) : White.Tag))
      (D.finite_toSet.measurableSet))
  have hu : ∀ z ∈ W, Measurable fun t => u t z := fun z hz =>
    Measurable.ite (hb z hz) measurable_const (hv z hz)
  have hn (t : T) (z : Site) : (z,u t z) ∉ D := by
    by_cases h : (z,v t z) ∈ D
    · rw [show u t z = c from ite_eq_left h]
      exact hc' z
    · rwa [show u t z = v t z from ite_eq_right h]
  have hf (K : Finset Site) := integrable_new hν X (W := W \ K) (v := u) hp hj hd
    (sdiff_subset.trans hw) ha (fun t z _ => hn t z)
    (fun z hz => hu z (mem_sdiff.mp hz).1) κ
  have hK (K : Finset Site) (hk : K ⊆ W) : MeasurableSet {t | met t = K} := by
    have h : {t | met t = K} = ⋂ z ∈ (W : Set Site), {t | (z,v t z) ∈ D ↔ z ∈ K} := by
      ext t
      simp only [Set.mem_iInter,Set.mem_ofPred_eq,mem_coe]
      constructor
      · intro e z hz
        rw [← e]
        exact ⟨fun h => mem_filter.mpr ⟨hz,h⟩,fun h => (mem_filter.mp h).2⟩
      · intro e
        ext z
        exact ⟨fun h => (e z (mem_filter.mp h).1).mp (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨hk h,(e z (hk h)).mpr h⟩⟩
    rw [h]
    refine MeasurableSet.biInter W.countable_toSet fun z hz => ?_
    by_cases hz' : z ∈ K
    · simpa only [hz',iff_true] using hb z hz
    · have e : {t | (z,v t z) ∈ D ↔ z ∈ K} = {t | (z,v t z) ∈ D}ᶜ := by
        ext t
        exact iff_false_right hz'
      rw [e]
      exact (hb z hz).compl
  have hi := integrable_finsetSum W.powerset fun K hk =>
    (hf K).indicator (hK K (mem_powerset.mp hk))
  refine hi.congr (.of_forall fun t => ?_)
  have hm : met t ∈ W.powerset := mem_powerset.mpr (filter_subset _ _)
  dsimp only
  rw [sum_eq_single_of_mem (met t) hm fun K _ h => Set.indicator_of_notMem
    (show t ∉ {t | met t = K} from fun e => h e.symm) _,
    Set.indicator_of_mem (show t ∈ {s | met s = met t} from rfl)]
  have hr : D ∪ tags (W \ met t) (u t) = D ∪ tags W (v t) := by
    ext j
    simp only [mem_union,tags,mem_image,mem_sdiff]
    refine or_congr_right' fun hD => ⟨?_,?_⟩
    · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      have h : (z,v t z) ∉ D := fun h => hz' (mem_filter.mpr ⟨hz,h⟩)
      exact ⟨z,hz,by rw [show u t z = v t z from ite_eq_right h]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,⟨hz,fun h => hD (mem_filter.mp h).2⟩,
        by rw [show u t z = v t z from ite_eq_right hD]⟩
  rw [hr]

/-- A panel whose precisions grow by the common factor 1 + t, next to any old
record in U. White labels of the old record at sites of W are allowed. -/
theorem integrable_growth (hν : ResamplesWindow β U ν) (X a : ℝ) {L : Finset Label}
    (hp : P ⊆ U) (hl : sites L ⊆ U) (hw : W ⊆ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    IntegrableOn (fun t : ℝ => cmi (Magnetic.H ν X) (Magnetic.old (truth P))
      (Magnetic.old (L ∪ (Panel.mk W (fun _ => (1+t)*a)).read)) (Magnetic.fresh A))
      (Set.Icc (0:ℝ) 1) :=
  integrable_record (v := fun t _ => (1+t)*a) hν X hp hl hw ha
    (fun _ _ => (measurable_id.const_add 1).mul_const a) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Measurable
end
