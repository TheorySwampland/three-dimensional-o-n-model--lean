module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Centering the rectangular-record hypothesis
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open Scaling.Equator.Window
open Report.White.Predict Report.Layer
open LayerBridge.Exterior (read continuous_read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}

namespace Centered

theorem translated_mean (hν : IsFreeBoundaryState betaChi ν)
    (a : Site) {F : SpinConfiguration 2 → ℝ} (hf : Continuous F) :
    (∫ σ, F (StatisticalMechanics.shift a σ) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have hm := (translationInvariant_iff ν).mp (Threshold.reflected hν).1.stationary a
  rw [← StatisticalMechanics.integral_translate a ν hf,hm]

theorem window (hν : IsFreeBoundaryState betaChi ν) (a : Site) (U : Finset Site)
    (η : Pattern 2 U) :
    windowDensity 2 (move a U) (betaChi,ν) (movePattern 2 a U η) =
      windowDensity 2 U (betaChi,ν) η := by
  have hc : Continuous (fun σ => conditionalDensity betaChi U σ η) :=
    (continuous_conditionalDensity 2 U).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  rw [windowDensity_apply,windowDensity_apply,← translated_mean hν a hc]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [conditionalDensity,conditionalDensity,weight_move,← integral_movePattern a U
    (QFTModel.ONModel3D.weight betaChi (move a U) (fun x => (σ x).val))]
  simp only [weight_move]

theorem entropy (hν : IsFreeBoundaryState betaChi ν) (a : Site) (U : Finset Site) :
    marginalEntropy ν (move a U) = marginalEntropy ν U := by
  have hm : Continuous (fun σ => Real.log (windowDensity 2 U (betaChi,ν) (read U σ))) :=
    ((windowDensity 2 U _).continuous.comp (continuous_read U)).log
      fun _ => (windowDensity_pos _ _ _).ne'
  rw [marginalEntropy,marginalEntropy,← translated_mean hν a hm]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun σ => ?_))
  have he : read (move a U) σ = movePattern 2 a U (read U (StatisticalMechanics.shift a σ)) := by
    funext x
    obtain ⟨i,rfl⟩ := (moveIndex a U).surjective x
    rw [movePattern_apply]
    rfl
  dsimp only
  rw [he,window hν]

private theorem unions (a : Site) (P Q : Finset Site) :
    move a (P ∪ Q) = move a P ∪ move a Q := Finset.map_union _ _

theorem translated_cmi (hν : IsFreeBoundaryState betaChi ν) (a : Site) (J P Q : Finset Site) :
    cmi ν (move a J) (move a P) (move a Q) = cmi ν J P Q := by
  simp only [cmi,← unions, entropy hν]

private theorem back (a : Site) (U : Finset Site) : move (-a) (move a U) = U := by
  ext x
  have h := mem_move (Λ := move a U) (-a) (a+x)
  simpa only [neg_add_cancel_left,mem_move] using h

private theorem centered (U : Finset Site) : move 0 U = U := by
  ext x
  simpa using mem_move (Λ := U) 0 x

def moved (a : Site) (e : Site × Site) : Site × Site := (a+e.1,a+e.2)

private theorem rect_shift (a : Site) (e : Site × Site) (x : Site) :
    a+x ∈ rect (moved a e) ↔ x ∈ rect e := by
  simp [Report.Layer.Ramp.mem_rect, moved]

private theorem record_shift (a : Site) (K : Finset (Site × Site)) :
    (K.image (moved a)).biUnion rect = move a (K.biUnion rect) := by
  ext x
  obtain ⟨y,rfl⟩ := (Equiv.addLeft a).surjective x
  change a+y ∈ (K.image (moved a)).biUnion rect ↔ a+y ∈ move a (K.biUnion rect)
  rw [mem_move, Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    exact ⟨d,hd,(rect_shift a d y).mp hx⟩
  · rintro ⟨d,hd,hx⟩
    exact ⟨_,Finset.mem_image_of_mem _ hd,(rect_shift a d y).mpr hx⟩

theorem bound (hν : IsFreeBoundaryState betaChi ν) {r m : ℕ} {A : ℝ}
    (h : ∀ K : Finset (Site × Site), K.card ≤ m → ∀ P Q : Finset Site,
      P ⊆ move 0 (box r) → Disjoint Q (move 0 (box (2*r))) →
      Disjoint P (K.biUnion rect) → Disjoint Q (K.biUnion rect) →
      cmi ν (K.biUnion rect) P Q ≤ A) : Budget.Bound ν r m A := by
  intro c K hk P Q hp hq hP hQ
  have hp' : move (-c) P ⊆ move (-c) (move c (box r)) := Finset.map_subset_map.mpr hp
  have hq' : Disjoint (move (-c) Q) (move (-c) (move c (box (2*r)))) :=
    (Finset.disjoint_map _).mpr hq
  rw [back] at hp' hq'
  have hb := h (K.image (moved (-c))) (Finset.card_image_le.trans hk)
    (move (-c) P) (move (-c) Q) (by rw [centered]; exact hp') (by rw [centered]; exact hq')
  rw [record_shift,translated_cmi hν] at hb
  exact hb ((Finset.disjoint_map _).mpr hP) ((Finset.disjoint_map _).mpr hQ)

end Centered

/-- Only centered panels are needed. All noncentral comparisons take
place at the level of the true-spin conditional information. -/
def OriginStep (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∃ d : Ramp.Rate, ∀ᶠ r : ℕ in atTop, ∀ K : Finset (Site × Site), K.card ≤ 9 →
    Ramp.Step d (Ramp.White.table hν (susceptibility ν r)) 0 r (K.biUnion rect)

theorem NineStep.origin (hs : NineStep hν) : OriginStep hν := by
  obtain ⟨d,hd⟩ := hs
  exact ⟨d,hd.mono fun _ h => h 0⟩

theorem OriginStep.strip (hs : OriginStep hν) : StripBudget ν := by
  obtain ⟨d,hd⟩ := hs
  let b := Ramp.White.enlarge d
  apply Budget.strip hν b.price_pos
  filter_upwards [hd, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((2*b.H)^(4*b.p))] with r hr hsize
  apply Centered.bound hν
  intro K hk P Q hp hq hP hQ
  exact (Ramp.White.enlarge_step (hr K hk)).bound hν (Ramp.White.point_bound hν r
    (le_max_right _ _)) hsize hp hq hP hQ

theorem OriginStep.iteration (hs : OriginStep hν) : Iteration ν := by
  obtain ⟨d,hd⟩ := hs
  refine ⟨Ramp.White.enlarge d,?_⟩
  filter_upwards [hd] with r hr
  exact ⟨_,Ramp.White.panelFee hν (susceptibility ν r),
    Ramp.White.point_bound hν r (le_max_right _ _),
    Ramp.White.enlarge_step (hr ∅ (by decide))⟩

theorem OriginStep.predict (hs : OriginStep hν) : Report.White.Predict ν :=
  (shield_of_strip hν hs.strip hs.iteration).predict hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
