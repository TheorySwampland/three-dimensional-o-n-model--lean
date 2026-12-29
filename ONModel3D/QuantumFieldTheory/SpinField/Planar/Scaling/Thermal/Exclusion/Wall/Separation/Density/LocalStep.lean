module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CrossCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Gated

/-! A local replacement of a reading can be checked inside a box
and its rim. External angular variables remain available in the
reading, even under a positive weight supported in the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

variable {I : Finset Site}

/-- Conditions for a local resampling rule. It leaves the rim fixed
and commutes with weighted exterior redraws. -/
structure LocalStep (I : Finset Site) (A : Set Site) (R : Reading → Reading) (ε : ℝ) :
    Prop where
  valid : ∀ X, Valid X → Valid (R X)
  scope : ∀ X, DependsOn X A → DependsOn (R X) A
  compare : ∀ X, Valid X → DependsOn X A → Cost (rim I) X (R X) ε
  exchange : ∀ J : Set Site, J ⊆ rim I → ∀ Y X, Valid Y → DependsOn Y (I : Set Site)ᶜ →
    Valid X → Patch.tilt (collar I) J Y (R X) = R (Patch.tilt (collar I) J Y X)

namespace LocalStep

variable {R : Reading → Reading}

theorem extend (h : LocalStep I A R ε) (hr : (rim I : Set Site) ⊆ A)
    (ha : A ⊆ collar I) (he : D ∩ collar I ⊆ A)
    (hz : IsBoundedObservable Z) (hn : ∀ σ, 0 ≤ Z σ) (hd : DependsOn Z (I : Set Site)ᶜ)
    (hx : Valid X) (hs : DependsOn X D)
    (hc : 0 ≤ C) (hb : PatchBound Z (rim I) C) :
    |(∫ σ, Z σ * X σ ∂vacuum) - ∫ σ, Z σ * R X σ ∂vacuum| ≤
      Real.sqrt (C * (2*ε)) := by
  obtain ⟨J,Y,hJ,hy,hY,hh⟩ := exterior_side hz hn hd
  have hj : J ⊆ rim I := hJ.trans (collar_overlap I).le
  let G := Patch.tilt (collar I) J Y X
  have hg : Valid G := tilt_valid _ _ hy hx
  have hG : DependsOn G A := (tilt_scope hY hs (collar_overlap I).le hj).mono
    (Set.union_subset he hr)
  rw [← tilted hz.1 hn,← tilted hz.1 hn,hh X hx (hs.mono (Set.subset_univ _)),
    hh (R X) (h.valid _ hx) (fun _ _ hu => congrArg (R X) (funext fun x => hu x (Set.mem_univ x))),h.exchange J hj Y X hy hY hx,
    tilted hz.1 hn,tilted hz.1 hn]
  refine (h.compare _ hg hG).outside hg (h.valid _ hg) hG (h.scope _ hG)
    ?_ (Resets.finite I).complement hd hz.1 (hz.integrable (freeState betaChi)) hn hc hb
  exact (Set.inter_subset_inter_left _ ha).trans (collar_overlap I).le

theorem vacuum_bound (h : LocalStep I A R ε) (hr : (rim I : Set Site) ⊆ A)
    (ha : A ⊆ collar I) (he : D ∩ collar I ⊆ A) (hx : Valid X) (hs : DependsOn X D)
    (hc : 1 ≤ C) :
    |(∫ σ, X σ ∂vacuum) - ∫ σ, R X σ ∂vacuum| ≤ Real.sqrt (C * (2*ε)) := by
  have hv : Valid (1 : Reading) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hb : PatchBound 1 (rim I) C := by
    intro Y hy _
    have hu := integral_mono (hy.int vacuum) (hv.int vacuum) (fun σ => (hy.2 σ).2)
    simp only [Pi.one_apply,integral_const,probReal_univ,one_smul] at hu
    simp only [Pi.one_apply,one_mul,sq]
    exact mul_le_mul_of_nonneg_right (hu.trans hc) (integral_nonneg fun σ => (hy.2 σ).1)
  have hm : IsBoundedObservable (1 : Reading) := ⟨hv.1,1,hv.abs⟩
  simpa only [Pi.one_apply,one_mul] using h.extend hr ha he hm
    (fun _ => zero_le_one) (fun _ _ _ => rfl) hx hs (zero_le_one.trans hc) hb

end LocalStep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
