module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Envelope

/-! Erase a common inner box before applying the vacuum forecast.
Subtract the conditional mean in each cell. The resulting score
is supported on the local record and is bounded by its envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory StatisticalMechanics
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {I : Finset Site} {L B K A : Set Site} {U X Y Z : Reading}

structure Layout (I : Finset Site) (L B K A : Set Site) : Prop where
  overlap : L ∩ B = K
  outside : B ⊆ (I : Set Site)ᶜ
  band : (Wall.rim I : Set Site) ⊆ A
  patch : L \ (I : Set Site) ⊆ A

theorem Layout.ring (h : Layout I L B K A) : K ⊆ A :=
  fun _ hx => h.patch ⟨(h.overlap.ge hx).1,h.outside (h.overlap.ge hx).2⟩

def residual (I : Finset Site) (L B K : Set Site) (U Z X : Reading) (σ : Patch.Spin) :=
  refresh I (fun τ => U τ * X τ) σ -
    refresh I U σ * share L B K (fun τ => U τ * Z τ) X σ

theorem residual_measurable (I : Finset Site) (L B K : Set Site)
    (hu : Valid U) (hz : Valid Z) (hx : Valid X) :
    Measurable (residual I L B K U Z X) :=
  (refresh_valid I (hu.mul hx)).1.sub ((refresh_valid I hu).1.mul
    (share_valid L B K (hu.mul hz) hx).1)

theorem residual_bound (I : Finset Site) (L B K : Set Site)
    (hu : Valid U) (hz : Valid Z) (hx : Valid X) (σ : Patch.Spin) :
    |residual I L B K U Z X σ| ≤ refresh I U σ := by
  have hv := refresh_valid I hu
  have hs := share_valid L B K (hu.mul hz) hx
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ ((hv.mul hs).2 σ).1).trans (refresh_product I hu hx σ),
      (sub_le_self _ ((refresh_valid I (hu.mul hx)).2 σ).1).trans
        (mul_le_of_le_one_right (hv.2 σ).1 (hs.2 σ).2)⟩

theorem Layout.local_score (h : Layout I L B K A) (hu : Valid U)
    (hs : DependsOn U (I : Set Site)) (Z : Reading) (hx : Valid X)
    (hl : DependsOn X L) : DependsOn (residual I L B K U Z X) A := by
  have hf : DependsOn (fun τ => U τ * X τ) ((I : Set Site) ∪ L) :=
    fun _ _ e => congrArg₂ (· * ·) (hs.mono Set.subset_union_left e)
      (hl.mono Set.subset_union_right e)
  have ht : ((I : Set Site) ∪ L) \ (I : Set Site) ⊆ A :=
    fun _ r => h.patch ⟨r.1.resolve_left r.2,r.2⟩
  have hv := (refresh_scope I (hu.mul hx) hf).mono (Set.union_subset ht h.band)
  exact fun _ _ e => congrArg₂ (· - ·) (hv e) (congrArg₂ (· * ·)
    ((refresh_rim hu hs).mono h.band e) ((share_on h.overlap _ hl).mono h.ring e))

theorem residual_pair (L B K : Set Site) (hu : Valid U) (hz : Valid Z)
    (hx : Valid X) (hy : Valid Y) (hZ : DependsOn Z (I : Set Site)ᶜ)
    (hY : DependsOn Y (I : Set Site)ᶜ)
    (he : DependsOn (share L B K (fun τ => U τ * Z τ) X) (I : Set Site)ᶜ) :
    (∫ σ, Z σ * (residual I L B K U Z X σ * Y σ) ∂vacuum) =
      (∫ σ, U σ * Z σ * (X σ * Y σ) ∂vacuum) -
        ∫ σ, U σ * Z σ * (share L B K (fun τ => U τ * Z τ) X σ * Y σ) ∂vacuum := by
  let Q := share L B K (fun τ => U τ * Z τ) X
  have hq := share_valid L B K (hu.mul hz) hx
  have h₁ : DependsOn (fun σ => Z σ * Y σ) (I : Set Site)ᶜ :=
    fun _ _ e => congrArg₂ (· * ·) (hZ e) (hY e)
  have h₂ : DependsOn (fun σ => Z σ * (Q σ * Y σ)) (I : Set Site)ᶜ :=
    fun _ _ e => congrArg₂ (· * ·) (hZ e) (congrArg₂ (· * ·) (he e) (hY e))
  have h₃ (σ) : Z σ * (residual I L B K U Z X σ * Y σ) =
      Z σ * Y σ * refresh I (fun τ => U τ * X τ) σ -
      Z σ * (Q σ * Y σ) * refresh I U σ := by
    dsimp only [residual,Q]
    ring
  simp_rw [h₃]
  rw [integral_sub (((hz.mul hy).mul (refresh_valid I (hu.mul hx))).int vacuum)
      (((hz.mul (hq.mul hy)).mul (refresh_valid I hu)).int vacuum),
    refresh_pair (hz.mul hy) (hu.mul hx) h₁,refresh_pair (hz.mul (hq.mul hy)) hu h₂]
  apply congrArg₂ (· - ·)
  · exact integral_congr_ae (.of_forall fun σ => by ring)
  exact integral_congr_ae (.of_forall fun σ => by dsimp only [Q]; ring)

theorem Layout.cancel (h : Layout I L B K A) (hu : Valid U) (hz : Valid Z)
    (hx : Valid X) (hy : Valid Y) (hZ : DependsOn Z (I : Set Site)ᶜ)
    (hX : DependsOn X L) (hY : DependsOn Y K) :
    (∫ σ, Z σ * (residual I L B K U Z X σ * Y σ) ∂vacuum) = 0 := by
  have hi := h.overlap.ge.trans (Set.inter_subset_right.trans h.outside)
  rw [residual_pair L B K hu hz hx hy hZ (hY.mono hi) ((share_on h.overlap _ hX).mono hi),
    share_pair h.overlap (hu.mul hz) hx hy hX hY,sub_self]

variable {T : Type} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {g : Patch.Spin → T} {F : T → Reading}

theorem Layout.select (h : Layout I L B K A) (hu : Valid U) (hz : Valid Z)
    (hZ : DependsOn Z (I : Set Site)ᶜ) (hg : Measurable g) (hd : DependsOn g B)
    (hf : ∀ i, Valid (F i)) (hl : ∀ i, DependsOn (F i) L) :
    (∫ σ, Z σ * residual I L B K U Z (F (g σ)) σ ∂vacuum) =
      (∫ σ, U σ * Z σ * (Forward.select g F σ) ∂vacuum) -
        ∫ σ, report L B K (fun τ => U τ * Z τ) (Forward.select g F) σ ∂vacuum := by
  let X := Forward.select g F
  let W := fun τ => U τ * Z τ
  have hv : Valid X := select_valid hg hf
  have hw : DependsOn (share L B K W X) B := by
    intro σ τ e
    have hb := h.overlap.ge.trans Set.inter_subset_right
    rw [show X = Forward.select g F from rfl,share_select L K W F hd,share_select L K W F hd,hd e]
    exact (share_on h.overlap _ (hl _)).mono hb e
  have h₁ := residual_pair L B K hu hz hv (Y := 1)
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩ hZ (fun _ _ _ => rfl) (hw.mono h.outside)
  simp only [Pi.one_apply,mul_one] at h₁
  rw [report_share h.overlap (hu.mul hz) hv,← h₁]
  refine integral_congr_ae (.of_forall fun σ => congrArg (Z σ * ·) ?_)
  have h₂ : refresh I (fun τ => U τ * X τ) σ =
      refresh I (fun τ => U τ * F (g σ) τ) σ := by
    simp only [refresh,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_fill I σ).measurable.aemeasurable (hu.mul hv).1.aestronglyMeasurable,
      integral_map (continuous_fill I σ).measurable.aemeasurable
        (hu.mul (hf (g σ))).1.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun η => ?_)
    have he : g (fillRegion I σ η) = g σ :=
      hd fun x hx => by rw [fillRegion,dite_eq_right (show x ∉ I from h.outside hx)]
    simp only [X,Forward.select,he]
  unfold residual
  rw [h₂]
  exact congrArg (fun q => refresh I (fun τ => U τ * F (g σ) τ) σ -
    refresh I U σ * q) (share_select L K W F hd σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
