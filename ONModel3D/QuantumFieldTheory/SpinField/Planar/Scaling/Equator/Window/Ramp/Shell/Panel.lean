module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Iteration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
import Mathlib.Tactic.Linarith

/-! Panel selection with arbitrary prior observations. A mark already
present retains its old value, so it can be deleted from the new panel
before applying the comparison between the two children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian

open Stress.Fixed.Construction.Displacement.Report


variable {ν : Channel.State} {X : ℝ} {U : Finset Site} {D : Finset Label}
    {c : Site} {r : ℕ} {L R : Panel} {d : Rate} {N : ℝ}

/-- Keep only labels which would be new. -/
def fresh (Y : Panel) (D : Finset Label) : Panel :=
  ⟨Y.support.filter (fun i => (Sum.inr (i,Y.weight i) : Label) ∉ D), Y.weight⟩

theorem fresh_read (Y : Panel) (D : Finset Label) :
    (fresh Y D).read = Y.read \ D := by
  ext j
  simp only [Panel.read, fresh, mem_image, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨i, ⟨hi, hn⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, hn⟩
  · rintro ⟨⟨i, hi, rfl⟩, hn⟩
    exact ⟨i, ⟨hi, hn⟩, rfl⟩

theorem fresh_fits {Y : Panel} (h : Y.Fits U N) (D : Finset Label) :
    (fresh Y D).Fits U N :=
  ⟨(filter_subset _ _).trans h.1, fun i hi => h.2 i (mem_filter.mp hi).1⟩

theorem fresh_union (Y : Panel) (D : Finset Label) :
    D ∪ (fresh Y D).read = D ∪ Y.read := by
  rw [fresh_read, union_sdiff_self_eq_union]

namespace Auxiliary

variable (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Label)
    (g : Gap c r ∅)

def price (W : Finset Site) := cmi (H ν X U) (truth g.P) D (truth W)

def fee (Y : Panel) := cmi (H ν X U) (truth g.P) D Y.read

def error (Y : Panel) := cmi (H ν X U) (truth g.P) (D ∪ Y.read) (truth g.Q)

def gain (Y : Panel) (A : Finset Site) :=
  cmi (H ν X U) (truth g.P) (D ∪ Y.read) (truth A)

def cross (L R Y : Panel) (A : Finset Site) :=
  cmi (H ν X U) L.read (D ∪ (Y.read ∪ truth A)) R.read

variable {ν X U D g}


theorem fee_le (hν : ResamplesWindow betaChi U ν) {W : Finset Site}
    {Y : Panel} (hw : W ⊆ g.middle) (hy : Y.support ⊆ W) :
    fee ν X U D g Y ≤ price ν X U D g W := by
  have h := reveal (submodular hν X)
    (truth_disjoint (g.middle_inner.mono_right hw)) Y.read D
  have hz : cmi (H ν X U) (truth g.P) (D ∪ truth W) Y.read = 0 := by
    apply private_channels hν X
    rw [sites_read]
    exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (hy hi))
  rwa [hz, add_zero] at h

theorem splice (hν : ResamplesWindow betaChi U ν) {Y : Panel} {A : Finset Site}
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hy : Y.support ⊆ g.middle) (ha : A ⊆ g.middle) :
    error ν X U D g Y ≤ error ν X U D g.left L + error ν X U D g.right R +
      (gain ν X U D g Y A + cross ν X U D L R Y A) := by
  have hp := g.middle_inner.mono_right ha
  have hq := g.middle_outer.mono_right ha
  have hm : cmi (H ν X U) (truth g.P) (D ∪ L.read ∪ truth g.left.Q)
      (Y.read ∪ truth A ∪ truth g.Q) = 0 := by
    apply private_channels hν X
    rw [sites_union, sites_union, sites_read, sites_truth, sites_truth]
    have he : g.middle ∪ g.Q ⊆ g.left.Q := by simpa only [empty_union] using g.far
    have hs := (union_subset_union (union_subset hy ha) (Subset.refl _)).trans he
    exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (hs hi))
  have hn : cmi (H ν X U) (truth g.Q) (D ∪ R.read ∪ truth g.right.P)
      (Y.read ∪ truth A ∪ L.read) = 0 := by
    apply private_channels hν X
    rw [sites_union, sites_union, sites_read, sites_truth, sites_read]
    have he : g.middle ∪ g.left.band ⊆ g.right.P := by simpa only [empty_union] using g.near
    have hs := (union_subset_union (union_subset hy ha) hl).trans he
    exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (hs hi))

  have hs := submodular hν X
  have es := two_ends hs (truth_disjoint g.left.apart)
    (truth_disjoint g.right.apart.symm)
    (disjoint_union_right.mpr ⟨truth_read _ Y, truth_disjoint hp⟩)
    (disjoint_union_right.mpr ⟨truth_read _ Y, truth_disjoint hq⟩)
    (truth_read g.Q L) (read_disjoint (g.side.mono hl hr)) hm hn
  have ep := reveal hs (truth_disjoint hp) (truth g.Q) (D ∪ Y.read)
  rw [union_assoc] at ep
  change error ν X U D g Y ≤ gain ν X U D g Y A + _ at ep
  change cmi (H ν X U) (truth g.P) (D ∪ (Y.read ∪ truth A)) (truth g.Q) ≤
    error ν X U D g.left L + error ν X U D g.right R + cross ν X U D L R Y A at es
  exact ep.trans (by linarith only [es])

/-- Here the geometric gap imposes no exclusions. All pins are
already in D, and either endpoint may include a pinned site. -/
structure Plan (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Label)
    (g : Gap c r ∅) (d : Rate) (N : ℝ) (Ω : Type) [MeasurableSpace Ω] where
  ρ : ProbabilityMeasure Ω
  W : Finset Site
  Y : Ω → Panel
  A : Ω → Finset Site
  inner : W ⊆ g.middle
  support : ∀ t, (Y t).Fits W (N ^ d.p)
  plan : ∀ t, A t ⊆ W
  budget : price ν X U D g W ≤ d.C * N ^ d.α
  finite : Integrable (fun t => gain ν X U D g (Y t) (A t)) ρ.toMeasure
  design : (∫ t, gain ν X U D g (Y t) (A t) ∂ρ.toMeasure) ≤
    d.C / (N ^ d.α) ^ 2 * (1 + price ν X U D g W)

variable {Ω : Type} [MeasurableSpace Ω]

def Plan.Compares (t : Plan ν X U D g d N Ω) (L R : Panel) : Prop :=
  Integrable (fun x => cross ν X U D L R (t.Y x) (t.A x)) t.ρ.toMeasure ∧
    (∫ x, cross ν X U D L R (t.Y x) (t.A x) ∂t.ρ.toMeasure) ≤ d.C / N ^ d.α


theorem Plan.select (t : Plan ν X U D g d N Ω) (hν : ResamplesWindow betaChi U ν)
    (he : t.Compares L R) (hm : 1 ≤ N ^ d.α)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band) :
    ∃ Y : Panel, Y.Fits g.band (N ^ d.p) ∧ fee ν X U D g Y ≤ d.C * N ^ d.α ∧
      error ν X U D g Y ≤ error ν X U D g.left L + error ν X U D g.right R +
        3 * d.C ^ 2 / N ^ d.α := by
  obtain ⟨x, hx⟩ := exists_le_integral (t.finite.add he.1)
  simp only [Pi.add_apply] at hx
  rw [integral_add t.finite he.1] at hx
  have hi := (t.support x).1.trans t.inner
  refine ⟨t.Y x, ⟨hi.trans g.middle_band, (t.support x).2⟩,
    (fee_le hν t.inner (t.support x).1).trans t.budget, ?_⟩
  apply (splice hν hl hr hi ((t.plan x).trans t.inner)).trans
  exact add_le_add le_rfl (hx.trans ((add_le_add t.design he.2).trans
    (budget_le d.constant hm t.budget)))

/-- The lower threshold Z for the ratio can depend on the
precision of the fixed old record, common to all descendants. -/
def Splits (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Label)
    (c : Site) (r : ℕ) (d : Rate) (Z : ℝ) : Prop :=
  ∀ (g : Gap c r ∅) (n : ℕ), g.Q ⊆ U → Ready d r g.width (ratio r n) →
    Z ≤ ratio r n → ratio r n ^ (4 * d.p) ≤ r →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (t : Plan ν X U D g d (ratio r n) Ω),
        ∀ L R : Panel, L.Fits g.left.band (ratio r n ^ (96 * d.p)) →
          R.Fits g.right.band (ratio r n ^ (96 * d.p)) → Disjoint D L.read →
          Disjoint D R.read → t.Compares L R

end Auxiliary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
