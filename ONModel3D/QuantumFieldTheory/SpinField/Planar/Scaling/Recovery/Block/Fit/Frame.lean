module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover

/-! Inclusion of rectangular layers and their separating walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel Label Table truth sites truth_union sites_union sites_truth sites_read
  truth_disjoint truth_read)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open Screen (region Separates)

variable {T : Finset Site} {n r k l : ℕ} {e : Site × Site}

theorem erode_subset (e : Site × Site) (k : ℕ) :
    rect (erode e k) ⊆ rect e := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have hi := mem_rect.mp hx i
  simp only [erode] at hi
  omega

theorem subset_inflate (e : Site × Site) (k : ℕ) :
    rect e ⊆ rect (inflate e k) := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have hi := mem_rect.mp hx i
  simp only [inflate]
  omega

theorem inflate_mono (e : Site × Site) (hl : k ≤ l) :
    rect (inflate e k) ⊆ rect (inflate e l) := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have hi := mem_rect.mp hx i
  simp only [inflate] at hi ⊢
  omega

theorem restore (e : Site × Site) (k : ℕ) :
    inflate (erode e k) k = e := by
  simp [inflate,erode]

theorem contained (e : Site × Site) (k l : ℕ) :
    rect (inflate (erode e k) l) ⊆ rect (inflate e l) := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have hi := mem_rect.mp hx i
  simp only [inflate,erode] at hi ⊢
  omega

theorem margin (e : Site × Site) (hn : 1 ≤ n) :
    neighborhood (rect e) \ rect e ⊆ rect (inflate e (12*n)) \ rect e := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_rect.mpr fun i => ?_,he⟩
  have hi := Cover.margin hx i
  simp only [inflate]
  omega

theorem inner (hc : neighborhood (rect (erode e k)) \ rect (erode e k) ⊆ region T r)
    (ha : region T (2*r) ⊆ rect (erode e (k/2))) (n : ℕ) :
    Separates T r (rect (erode e k))
      (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n)))
      (rect (erode e k)) := by
  have hd : Disjoint (rect e)
      (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n))) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (subset_inflate e _ hx)
  exact ⟨hc, hd.mono_left (ha.trans (erode_subset e _)),
    .inl ⟨Subset.refl _, hd.mono_left (erode_subset e _)⟩⟩

theorem outer (hc : neighborhood (rect (inflate e k)) \ rect (inflate e k) ⊆ region T r)
    (ha : region T (2*r) ⊆ rect (inflate e (2*k)) \ rect (inflate e (k/2))) (n : ℕ) :
    Separates T r (rect (inflate e (12*n)) \ rect (inflate e k))
      (rect (erode e (12*n))) (rect (inflate e k)) := by
  refine ⟨hc,disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (ha hx)).2
    (subset_inflate e _ (erode_subset e _ hy)),.inr ⟨?_,?_⟩⟩
  · exact (erode_subset e _).trans (subset_inflate e _)
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

theorem outer_room (e : Site × Site) (hk : k ≤ n) :
    rect (inflate e (2*k)) \ rect (inflate e (k/2)) ⊆
      rect (inflate e (12*n)) \ rect e :=
  sdiff_subset_sdiff (inflate_mono e (by omega)) (subset_inflate e _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit
end
