module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Shell

/-! Partition the plan by the exact set and by the sites at
which a genuinely new label survives. The uncountable label key
is never evaluated jointly against an infinite white field. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord_cont)
open Ramp (Panel Label Ready Rate Gap sites truth)
open Ramp.White (Tag labels)
open Ramp.Shell
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {C D ν K N X T : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ U W J A : Finset Site} {B : Finset Label} {L R Y : Panel}
    {c : Site} {r : ℕ} {g : Gap c r ∅} {d : Rate}
    {Ω : Type} [MeasurableSpace Ω]

namespace Mask

abbrev onSites (W : Finset Site) (Y : Panel) : Panel :=
  ⟨W,Y.weight⟩

theorem moves {I : Type} [Fintype I] (Z : Channel ↥Λ I) (X : ℝ) (hw : W ⊆ Λ)
    (Y : Ω → Panel) (h : ∀ i, Measurable (fun t => (Y t).weight i)) :
    Channel.Moves (fun t => Z.join (L := ↥W × Fin 2) (panel (onSites W (Y t)) X hw)) := by
  unfold Channel.Moves
  apply Measurable.of_eval
  intro k
  rcases k with i | ⟨i,j⟩
  · exact (measurable_pi_apply i).comp (Z.signal_cont.measurable.comp measurable_snd)
  exact (((h i.val).div_const X).sqrt.comp measurable_fst).mul
    ((coord_cont j (⟨i.val,hw i.property⟩ : ↥Λ)).measurable.comp measurable_snd)

theorem cell (A : Ω → Finset Site) (h : ∀ i, MeasurableSet {t | i ∈ A t}) (J : Finset Site) :
    MeasurableSet {t | A t = J} := by
  rw [show {t | A t = J} = ⋂ i, {t | i ∈ A t ↔ i ∈ J} by
    ext t
    simp [Finset.ext_iff]]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ J
  · simp only [hi,iff_true]
    exact h i
  simp only [hi,iff_false]
  exact (h i).compl

theorem available (B : Finset Label) (Y : Ω → Panel)
    (hw : ∀ i, Measurable (fun t => (Y t).weight i))
    (hy : ∀ i, MeasurableSet {t | i ∈ (Y t).support}) (i : Site) :
    MeasurableSet {t | i ∈ (fresh (Y t) B).support} := by
  have hm : Measurable (fun t => (i,(Y t).weight i)) := measurable_const.prodMk (hw i)
  have hn : MeasurableSet {t | (i,(Y t).weight i) ∈ B.toRight} :=
    hm B.toRight.countable_toSet.measurableSet
  simp only [mem_toRight] at hn
  simp only [fresh,mem_filter]
  exact (hy i).inter hn.compl

theorem erase (B : Finset Label) (Y : Panel) (A : Finset Site) :
    labels (B.toLeft ∪ A) (B.toRight ∪ tags Y) =
      labels (B.toLeft ∪ A) (B.toRight ∪ tags (fresh Y B)) := by
  rw [← labels_aux,← labels_aux,← union_assoc,← union_assoc,fresh_union]

theorem fixed {J₀ : Finset Site} (σ : SpinConfiguration 2) (X : ℝ) (g : Gap c r J₀)
    (hB : sites B ⊆ U) (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hy : Y.support ⊆ g.middle) (hu : g.band ⊆ U) (ha : A ⊆ U)
    (l : L.support ⊆ U) (u : R.support ⊆ U) (v : U ⊆ Λ) (hw : W ⊆ Λ)
    (hd : ∀ j ∈ B.toRight, j.1 ∈ Λ)
    (h₁ : Disjoint B L.read) (h₂ : Disjoint B R.read)
    (hA : A = J) (hW : (fresh Y B).support = W) :
    Auxiliary.cross (volumeLaw betaChi Λ 0 σ) X U B L R Y A =
      ((table B.toRight X hd).join (panel (onSites W Y) X hw)).info
        (panel L X (l.trans v)) (panel R X (u.trans v))
        (freeGraph betaChi_pos.le Λ) (observedSites Λ (B.toLeft ∪ J)) := by
  subst J W
  have ht := hy.trans (g.middle_band.trans hu)
  rw [auxiliary_cross _ _ hB l u ht ha,erase B Y A,cmi_excess _ _
    (Ramp.read_disjoint ((g.side.mono_left hl).mono_right hr))]
  have hz : Disjoint B (fresh Y B).read := by rw [fresh_read]; exact disjoint_sdiff
  have hf := bottom_fresh g hl hr ((filter_subset _ _).trans hy) h₁ h₂ (Y := fresh Y B)
  have hj := (Layout.of_table B.toRight X hd).join (Layout.of_panel (fresh Y B) X hw)
    (tags_fresh hz)
  have hs := (bottom_sites hB ht ha).1.trans v
  have he := hj.excess_eq (Layout.of_panel L X (l.trans v)) (Layout.of_panel R X (u.trans v))
    σ betaChi_pos.le hs hf.1 hf.2 (tags_apart ((g.side.mono_left hl).mono_right hr))
  rw [tags_read,tags_read] at he
  exact he

end Mask

theorem fixed_integrable {J₀ : Finset Site} (g : Gap c r J₀) (σ : SpinConfiguration 2)
    (hB : sites B ⊆ U) (hu : move c (box (2*r)) ⊆ U) (hv : U ⊆ Λ)
    (ρ : ProbabilityMeasure Ω) (Y : Ω → Panel) (A : Ω → Finset Site)
    (hW : W ⊆ g.middle) (hs : ∀ x, (Y x).support ⊆ W) (ht' : ∀ x, A x ⊆ W)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (h₁ : Disjoint B L.read) (h₂ : Disjoint B R.read)
    (hw : ∀ i, Measurable (fun x => (Y x).weight i))
    (hy : ∀ i, MeasurableSet {x | i ∈ (Y x).support})
    (ha : ∀ i, MeasurableSet {x | i ∈ A x}) :
    Integrable (fun x => Auxiliary.cross (volumeLaw betaChi Λ 0 σ) X U B
      L R (Y x) (A x)) ρ.toMeasure := by
  let f (x : Ω) := (fresh (Y x) B).support
  have hf (x) : f x ⊆ W := (filter_subset _ _).trans (hs x)
  have hf' : ∀ i, MeasurableSet {x | i ∈ f x} := Mask.available B Y hw hy
  let cell (J W : Finset Site) := {x | A x = J} ∩ {x | f x = W}
  have hm (J W) : MeasurableSet (cell J W) :=
    (Mask.cell A ha J).inter (Mask.cell f hf' W)
  have he : (⋃ J ∈ W.powerset, ⋃ Z ∈ W.powerset, cell J Z) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact Set.mem_iUnion.mpr ⟨A x,Set.mem_iUnion.mpr ⟨mem_powerset.mpr (ht' x),
      Set.mem_iUnion.mpr ⟨f x,Set.mem_iUnion.mpr ⟨mem_powerset.mpr (hf x),rfl,rfl⟩⟩⟩⟩
  rw [← integrableOn_univ,← he,integrableOn_finset_iUnion]
  intro J _
  rw [integrableOn_finset_iUnion]
  intro W hV
  have l := hl.trans ((band_cover g.left).trans hu)
  have u := hr.trans ((band_cover g.right).trans hu)
  have hU := (band_cover g).trans hu
  have ht := hW.trans (g.middle_band.trans hU)
  have hd : ∀ j ∈ B.toRight, j.1 ∈ Λ := by
    intro j hj
    exact hv (hB (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hj)))
  have hZ := (mem_powerset.mp hV).trans (ht.trans hv)
  have hi := Channel.info_integrable (panel L X (l.trans hv)) (panel R X (u.trans hv)) _
    (freeGraph betaChi_pos.le Λ) (observedSites Λ (B.toLeft ∪ J))
    (Mask.moves (table B.toRight X hd) X hZ Y hw) ρ.toMeasure
  refine hi.integrableOn.congr_fun (fun x hx => ?_) (hm J W)
  exact (Mask.fixed σ X g hB hl hr ((hs x).trans hW) hU
    ((ht' x).trans ht) l u hv hZ hd h₁ h₂ hx.1 hx.2).symm

theorem auxiliary_integrable (σ : SpinConfiguration 2)
    (hB : sites B ⊆ U) (hu : move c (box (2*r)) ⊆ U) (hv : U ⊆ Λ)
    (t : Auxiliary.Plan (volumeLaw betaChi Λ 0 σ) X U B g d N Ω)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (h₁ : Disjoint B L.read) (h₂ : Disjoint B R.read)
    (hw : ∀ i, Measurable (fun x => (t.Y x).weight i))
    (hy : ∀ i, MeasurableSet {x | i ∈ (t.Y x).support})
    (ha : ∀ i, MeasurableSet {x | i ∈ t.A x}) :
    Integrable (fun x => Auxiliary.cross (volumeLaw betaChi Λ 0 σ) X U B
      L R (t.Y x) (t.A x)) t.ρ.toMeasure := by
  exact fixed_integrable g σ hB hu hv t.ρ t.Y t.A t.inner (fun x => (t.support x).1)
    t.plan hl hr h₁ h₂ hw hy ha

theorem compares_measurable (a : Calibration μ D C ν) (d : Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {r : ℕ} {U Λ : Finset Site} (g : Gap c r ∅),
      Ready d r g.width N → ∀ (σ : SpinConfiguration 2) {X T : ℝ} (B : Finset Label),
      0 < X → sites B ⊆ U → move c (box (2*r)) ⊆ U → U ⊆ Λ → move c (box (4*r)) ⊆ Λ →
      Limited B.toRight T →
      (T + N^d.p)/X ≤ N^(96*(d.p+1)) / boxSum μ r →
      N^(96*d.p)/X ≤ N^(96*(d.p+1)) / boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (t : Auxiliary.Plan (volumeLaw betaChi Λ 0 σ) X U B g d N Ω),
      (∀ x, ∃ R : Finset (Site × Site), B.toLeft ∪ t.A x = R.biUnion rect ∧
        (R.card : ℝ) ≤ N^q) →
      Mean μ t.ρ g.left.band g.right.band (fun x => B.toLeft ∪ t.A x) Λ r
        (K / N^(exponent (d.p+1) (q+1))) →
      ∀ (L R : Panel), L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) → Disjoint B L.read → Disjoint B R.read →
      (∀ i, Measurable (fun x => (t.Y x).weight i)) →
      (∀ i, MeasurableSet {x | i ∈ (t.Y x).support}) →
      (∀ i, MeasurableSet {x | i ∈ t.A x}) → t.Compares L R := by
  filter_upwards [compares a d q hk] with N h
  intro c r U Λ g hg σ X T B hx hB hu hu' hv hT hX hM Ω inst t ho hm L R hl hr h₁ h₂ hw hy ha
  exact h g hg σ B hx hB hu hu' hv hT hX hM t ho hm L R hl hr h₁ h₂
    (auxiliary_integrable σ hB hu hu' t hl.1 hr.1 h₁ h₂ hw hy ha)

open scoped Topology

/-- Integrability on the full lattice follows along the free
exhaustion. The dominating constant is independent of the hidden
volume, the bottom panel, and the additional exact record. -/
theorem cross_integrable (hμ : IsFreeBoundaryState betaChi μ)
    (g : Gap c r J) (ρ : ProbabilityMeasure Ω) (Y : Ω → Panel) (A : Ω → Finset Site)
    (hW : W ⊆ g.middle) (hs : ∀ x, (Y x).support ⊆ W) (ha : ∀ x, A x ⊆ W)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hw : ∀ i, Measurable (fun x => (Y x).weight i))
    (hy : ∀ i, MeasurableSet {x | i ∈ (Y x).support})
    (ht : ∀ i, MeasurableSet {x | i ∈ A x}) :
    Integrable (fun x => g.cross (Ramp.White.table hμ (boxSum μ r)) L R (Y x) (A x)) ρ.toMeasure := by
  let X := boxSum μ r
  let U := J ∪ move c (box (2*r))
  let F (Λ : Finset Site) (x : Ω) := if U ⊆ Λ then
    Auxiliary.cross (XY.freeLaw betaChi Λ) X U (truth J) L R (Y x) (A x) else 0
  have hv : move c (box (2*r)) ⊆ U := subset_union_right
  have hi : J ⊆ U := subset_union_left
  have hu := hW.trans (g.middle_band.trans ((band_cover g).trans hv))
  have hB : sites (truth J) ⊆ U := by rwa [Ramp.sites_truth]
  have hL := hl.trans ((band_cover g.left).trans hv)
  have hR := hr.trans ((band_cover g.right).trans hv)
  have hf (Λ) : Integrable (F Λ) ρ.toMeasure := by
    by_cases h : U ⊆ Λ
    · simp only [F,ite_eq_left h]
      exact fixed_integrable g XY.aligned hB hv h ρ Y A hW hs ha hl hr
        (Ramp.truth_read J L) (Ramp.truth_read J R) hw hy ht
    simp only [F,ite_eq_right h]
    exact integrable_const _
  have he (Λ : Finset Site) (h : U ⊆ Λ) (x) :
      F Λ x = excess (XY.freeLaw betaChi Λ) X L.read (background (J ∪ A x) (Y x)) R.read := by
    have hj : (truth J).toLeft = J := by ext i; simp
    have h₀ : (truth J).toRight = ∅ := by ext i; simp [truth]
    rw [show F Λ x = Auxiliary.cross (XY.freeLaw betaChi Λ) X U (truth J) L R (Y x) (A x)
      from ite_eq_left h, auxiliary_cross _ _ hB hL hR
      ((hs x).trans hu) ((ha x).trans hu),hj,h₀,empty_union,labels,tags_read]
    exact cmi_excess _ _ (Ramp.read_disjoint ((g.side.mono_left hl).mono_right hr)) _
  have hlim (x) : Tendsto (fun Λ => F Λ x) atTop
      (𝓝 (g.cross (Ramp.White.table hμ X) L R (Y x) (A x))) := by
    rw [cross_excess hμ X g hl hr]
    refine (excess_limit hμ X _ _ _).congr' ?_
    filter_upwards [eventually_ge_atTop U] with Λ hΛ
    exact (he Λ hΛ x).symm
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun Λ => (hf Λ).aestronglyMeasurable) (ae_of_all _ hlim)
  let m (P : Panel) := ∑ i : ↥P.support × Fin 2, |Real.sqrt (P.weight i.1.val / X)|
  let b : ℝ := Fintype.card (↥L.support × Fin 2) *
    (Fintype.card (↥R.support × Fin 2) * (2 * (m L * m R))^2) / 2
  refine Integrable.of_bound hm b (ae_of_all _ fun x => le_of_tendsto (hlim x).norm ?_)
  filter_upwards [eventually_ge_atTop U] with Λ hΛ
  change ‖F Λ x‖ ≤ b
  have hv' := ((hs x).trans hu).trans hΛ
  have hs' := (union_subset hi ((ha x).trans hu)).trans hΛ
  rw [he Λ hΛ,Real.norm_eq_abs]
  unfold X
  rw [excess_free μ g hl hr ((hs x).trans hW) (hL.trans hΛ) (hR.trans hΛ) hv' hs']
  exact Channel.uniform ..

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
