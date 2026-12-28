module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Panel

/-! Apply finite-volume avoidance to a ramp inside a shell with
a pre-existing true and white record. Coincident bottom labels
are counted only once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Ramp (Panel Label Ready Rate Gap sites truth)
open Ramp.White (Tag labels)
open Ramp.Shell
open UniqueCFT.Entropy (cmi)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {C D ν K N X T Z : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ U W J A : Finset Site} {B : Finset Label} {L R Y : Panel}
    {c : Site} {r : ℕ} {g : Gap c r ∅} {d : Rate}
    {Ω : Type} [MeasurableSpace Ω]

theorem tags_fresh (h : Disjoint B Y.read) : Disjoint B.toRight (tags Y) := by
  rw [← tags_read] at h
  exact disjoint_left.mpr fun j hj hy => disjoint_left.mp h
    (mem_toRight.mp hj) (mem_image_of_mem _ hy)

theorem labels_aux (B : Finset Label) (Y : Panel) (A : Finset Site) :
    B ∪ (Y.read ∪ truth A) = labels (B.toLeft ∪ A) (B.toRight ∪ tags Y) := by
  rw [labels_join,tags_read,labels,Ramp.truth_union]
  refine Eq.trans (congrArg (· ∪ (Y.read ∪ truth A))
    (show truth B.toLeft ∪ B.toRight.image Sum.inr = B from labels_eq B).symm) ?_
  ac_rfl

theorem auxiliary_cross (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ)
    (hB : sites B ⊆ U) (hl : L.support ⊆ U) (hr : R.support ⊆ U)
    (hy : Y.support ⊆ U) (ha : A ⊆ U) :
    Auxiliary.cross ν X U B L R Y A =
      cmi (Ramp.White.H ν X) L.read (labels (B.toLeft ∪ A) (B.toRight ∪ tags Y)) R.read := by
  let F := B ∪ (Y.read ∪ truth A)
  have hF : sites F ⊆ U := by
    simp only [F,Ramp.sites_union,Ramp.sites_read,Ramp.sites_truth]
    exact union_subset hB (union_subset hy ha)
  have h₁ : sites (L.read ∪ F) ⊆ U := by
    rw [Ramp.sites_union,Ramp.sites_read]
    exact union_subset hl hF
  have h₂ : sites (F ∪ R.read) ⊆ U := by
    rw [Ramp.sites_union,Ramp.sites_read]
    exact union_subset hF hr
  have h₃ : sites (L.read ∪ F ∪ R.read) ⊆ U := by
    rw [Ramp.sites_union,Ramp.sites_read]
    exact union_subset h₁ hr
  rw [← labels_aux]
  change cmi (H ν X U) L.read F R.read = cmi (Ramp.White.H ν X) L.read F R.read
  rw [cmi,cmi,H_of_subset ν X h₁,H_of_subset ν X h₂,H_of_subset ν X hF,H_of_subset ν X h₃]

theorem bottom_sites (hB : sites B ⊆ U) (hy : Y.support ⊆ U) (ha : A ⊆ U) :
    B.toLeft ∪ A ⊆ U ∧ ∀ j ∈ B.toRight ∪ tags Y, j.1 ∈ U := by
  have hl : B.toLeft ⊆ U := by
    intro i hi
    exact hB (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toLeft.mp hi))
  refine ⟨union_subset hl ha,fun j hj => ?_⟩
  rcases mem_union.mp hj with hb|hm
  · exact hB (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hb))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  exact hy hi

theorem bottom_fresh (g : Gap c r J)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hy : Y.support ⊆ g.middle) (h₁ : Disjoint B L.read) (h₂ : Disjoint B R.read) :
    Disjoint (B.toRight ∪ tags Y) (tags L) ∧ Disjoint (B.toRight ∪ tags Y) (tags R) := by
  constructor
  · refine disjoint_union_left.mpr ⟨tags_fresh h₁,tags_apart (disjoint_left.mpr ?_)⟩
    intro x hx hv
    exact (mem_sdiff.mp (hy hx)).2 (mem_sdiff.mp (hl hv)).1
  refine disjoint_union_left.mpr ⟨tags_fresh h₂,tags_apart (disjoint_left.mpr ?_)⟩
  intro x hx hv
  exact (mem_sdiff.mp (hr hv)).2 (mem_sdiff.mp (hy hx)).1

/-- The finite shell can carry old white labels, including
copies of some labels of the new bottom panel. No new displacement
or exchange of the pins is needed. -/
theorem compares (a : Calibration μ D C ν) (d : Rate) (q : ℕ) (hk : 0 ≤ K) :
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
      Integrable (fun x => Auxiliary.cross (volumeLaw betaChi Λ 0 σ) X U B
        L R (t.Y x) (t.A x)) t.ρ.toMeasure → t.Compares L R := by
  filter_upwards [finite_decay a (d.p+1) q 1 hk,eventually_ge_atTop (8:ℝ)] with N h hn
  intro c r U Λ g hg σ X T B hx hB hu hu' hv hT hX hM Ω inst t ho hm L R hl hr h₁ h₂ hi
  obtain ⟨_,hr',hw,_,hb⟩ := ready d g hn hg
  have hN : 0 ≤ N := by linarith only [hn]
  let Z := max (T + N^d.p) (N^(96*d.p))
  have hp : Z / X ≤ N^(96*(d.p+1)) / boxSum μ r := by
    rcases max_choice (T + N^d.p) (N^(96*d.p)) with he|he
    · exact (congrArg (· / X) he).trans_le hX
    exact (congrArg (· / X) he).trans_le hM
  have ht : t.W ⊆ U := t.inner.trans (g.middle_band.trans ((band_cover g).trans hu))
  have he (x) := auxiliary_cross (volumeLaw betaChi Λ 0 σ) X hB
    (hl.1.trans ((band_cover g.left).trans hu))
    (hr.1.trans ((band_cover g.right).trans hu))
    ((t.support x).1.trans ht) ((t.plan x).trans ht)
  refine ⟨hi,le_trans ?_ hb⟩
  simp_rw [he] at hi ⊢
  have hy (x) : (t.Y x).support ⊆ g.middle := (t.support x).1.trans t.inner
  have hf (x) := bottom_fresh g hl.1 hr.1 (hy x) h₁ h₂
  have hs (x) := bottom_sites hB ((t.support x).1.trans ht) ((t.plan x).trans ht)
  have hz : N^(96*d.p) ≤ Z := le_max_right ..
  have hv' (x) : Limited (B.toRight ∪ tags (t.Y x)) Z :=
    (hT.union (tags_limited (pow_nonneg hN _) (t.support x))).raise (le_max_left ..)
  have hc := h g hw hr' σ hx hp t.ρ (fun _ => L) (fun _ => R)
    (fun x => B.toRight ∪ tags (t.Y x)) (fun x => B.toLeft ∪ t.A x)
    (fun _ => ⟨hl.1,fun j hj => ⟨(hl.2 j hj).1,(hl.2 j hj).2.trans hz⟩⟩)
    (fun _ => ⟨hr.1,fun j hj => ⟨(hr.2 j hj).1,(hr.2 j hj).2.trans hz⟩⟩)
    hv' (fun x => (hf x).1) (fun x => (hf x).2)
    (fun x => (hs x).1.trans hu') (fun x j hj => hu' ((hs x).2 j hj))
    hv ho hm hi
  simpa only [pow_one] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
