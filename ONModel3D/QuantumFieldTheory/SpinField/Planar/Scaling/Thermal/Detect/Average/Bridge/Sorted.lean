module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sorted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Shell

/-! Partition the plan by the exact set and by the sites at which a
genuinely new label survives, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge

variable {β : ℝ}

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)

open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord_cont)
open Ramp (Panel Label Ready Rate Gap sites truth)
open Ramp.White (Tag labels)
open Ramp.Shell
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {C D ν K N X T : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ U W J A : Finset Site} {B : Finset Ramp.Label} {L R Y : Ramp.Panel}
    {c : Site} {r : ℕ} {g : Ramp.Gap c r ∅} {d : Ramp.Rate}
    {Ω : Type} [MeasurableSpace Ω]

namespace Mask
open Scaling.Equator.Window.Bridge.Mask

variable [Coupling β] in
theorem fixed {J₀ : Finset Site} (σ : SpinConfiguration 2) (X : ℝ) (g : Ramp.Gap c r J₀)
    (hB : Ramp.sites B ⊆ U) (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hy : Y.support ⊆ g.middle) (hu : g.band ⊆ U) (ha : A ⊆ U)
    (l : L.support ⊆ U) (u : R.support ⊆ U) (v : U ⊆ Λ) (hw : W ⊆ Λ)
    (hd : ∀ j ∈ B.toRight, j.1 ∈ Λ)
    (h₁ : Disjoint B L.read) (h₂ : Disjoint B R.read)
    (hA : A = J) (hW : (fresh Y B).support = W) :
    Auxiliary.cross (volumeLaw β Λ 0 σ) X U B L R Y A =
      ((Bridge.table B.toRight X hd).join (panel (onSites W Y) X hw)).info
        (panel L X (l.trans v)) (panel R X (u.trans v))
        (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ (B.toLeft ∪ J)) := by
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
    σ (coupling_pos β).le hs hf.1 hf.2 (tags_apart ((g.side.mono_left hl).mono_right hr))
  rw [tags_read,tags_read] at he
  exact he

end Mask

variable [Coupling β] in
theorem fixed_integrable {J₀ : Finset Site} (g : Ramp.Gap c r J₀) (σ : SpinConfiguration 2)
    (hB : Ramp.sites B ⊆ U) (hu : move c (box (2*r)) ⊆ U) (hv : U ⊆ Λ)
    (ρ : ProbabilityMeasure Ω) (Y : Ω → Ramp.Panel) (A : Ω → Finset Site)
    (hW : W ⊆ g.middle) (hs : ∀ x, (Y x).support ⊆ W) (ht' : ∀ x, A x ⊆ W)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (h₁ : Disjoint B L.read) (h₂ : Disjoint B R.read)
    (hw : ∀ i, Measurable (fun x => (Y x).weight i))
    (hy : ∀ i, MeasurableSet {x | i ∈ (Y x).support})
    (ha : ∀ i, MeasurableSet {x | i ∈ A x}) :
    Integrable (fun x => Auxiliary.cross (volumeLaw β Λ 0 σ) X U B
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
    (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ (B.toLeft ∪ J))
    (Mask.moves (Bridge.table B.toRight X hd) X hZ Y hw) ρ.toMeasure
  refine hi.integrableOn.congr_fun (fun x hx => ?_) (hm J W)
  exact (Mask.fixed σ X g hB hl hr ((hs x).trans hW) hU
    ((ht' x).trans ht) l u hv hZ hd h₁ h₂ hx.1 hx.2).symm

variable [Coupling β] in
theorem auxiliary_integrable (σ : SpinConfiguration 2)
    (hB : Ramp.sites B ⊆ U) (hu : move c (box (2*r)) ⊆ U) (hv : U ⊆ Λ)
    (t : Auxiliary.Plan (volumeLaw β Λ 0 σ) X U B g d N Ω)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (h₁ : Disjoint B L.read) (h₂ : Disjoint B R.read)
    (hw : ∀ i, Measurable (fun x => (t.Y x).weight i))
    (hy : ∀ i, MeasurableSet {x | i ∈ (t.Y x).support})
    (ha : ∀ i, MeasurableSet {x | i ∈ t.A x}) :
    Integrable (fun x => Auxiliary.cross (volumeLaw β Λ 0 σ) X U B
      L R (t.Y x) (t.A x)) t.ρ.toMeasure := by
  exact fixed_integrable g σ hB hu hv t.ρ t.Y t.A t.inner (fun x => (t.support x).1)
    t.plan hl hr h₁ h₂ hw hy ha

theorem compares_measurable (a : Calibrated D C ν) (d : Ramp.Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β μ → ∀ {c : Site} {r : ℕ} {U Λ : Finset Site} (g : Ramp.Gap c r ∅),
      (r:ℝ) * Thermal.m β ≤ 1 → Ramp.Ready d r g.width N → ∀ (σ : SpinConfiguration 2) {X T : ℝ} (B : Finset Ramp.Label),
      0 < X → Ramp.sites B ⊆ U → move c (box (2*r)) ⊆ U → U ⊆ Λ → move c (box (4*r)) ⊆ Λ →
      Limited B.toRight T →
      (T + N^d.p)/X ≤ N^(96*(d.p+1)) / NonGaussian.boxSum μ r →
      N^(96*d.p)/X ≤ N^(96*(d.p+1)) / NonGaussian.boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (t : Auxiliary.Plan (volumeLaw β Λ 0 σ) X U B g d N Ω),
      (∀ x, ∃ R : Finset (Site × Site), B.toLeft ∪ t.A x = R.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∧
        (R.card : ℝ) ≤ N^q) →
      Mean β μ t.ρ g.left.band g.right.band (fun x => B.toLeft ∪ t.A x) Λ r
        (K / N^(exponent (d.p+1) (q+1))) →
      ∀ (L R : Ramp.Panel), L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) → Disjoint B L.read → Disjoint B R.read →
      (∀ i, Measurable (fun x => (t.Y x).weight i)) →
      (∀ i, MeasurableSet {x | i ∈ (t.Y x).support}) →
      (∀ i, MeasurableSet {x | i ∈ t.A x}) → t.Compares L R := by
  filter_upwards [compares a d q hk] with N h
  intro β μ _ hμ c r U Λ g hmass hg σ X T B hx hB hu hu' hv hT hX hM Ω inst t ho hm L R hl hr h₁ h₂ hw hy ha
  exact h β μ hμ g hmass hg σ B hx hB hu hu' hv hT hX hM t ho hm L R hl hr h₁ h₂
    (auxiliary_integrable σ hB hu hu' t hl.1 hr.1 h₁ h₂ hw hy ha)

open scoped Topology

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
end
