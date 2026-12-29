module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.LocalStep

/-! Keep the same replacement reading under the vacuum and the law
with the two insertions. Each replacement adds its own error. -/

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

structure Change (Z X Y : Reading) (ε : ℝ) : Prop where
  valid : Valid Y
  empty : |(∫ σ, X σ ∂vacuum) - ∫ σ, Y σ ∂vacuum| ≤ ε
  full : |(∫ σ, Z σ * X σ ∂vacuum) - ∫ σ, Z σ * Y σ ∂vacuum| ≤ ε

theorem Change.refl (Z : Reading) (hx : Valid X) : Change Z X X 0 :=
  ⟨hx,by simp,by simp⟩

theorem Change.trans {W : Reading} (h₁ : Change Z X Y ε) (h₂ : Change Z Y W C) :
    Change Z X W (ε+C) :=
  ⟨h₂.valid,(abs_sub_le ..).trans (add_le_add h₁.empty h₂.empty),
    (abs_sub_le ..).trans (add_le_add h₁.full h₂.full)⟩

theorem Change.mono (h : Change Z X Y ε) (he : ε ≤ C) : Change Z X Y C :=
  ⟨h.valid,h.empty.trans he,h.full.trans he⟩

theorem LocalStep.change {R : Reading → Reading} (h : LocalStep I A R ε)
    (hr : (rim I : Set Site) ⊆ A) (ha : A ⊆ collar I) (he : D ∩ collar I ⊆ A)
    (hz : IsBoundedObservable Z) (hn : ∀ σ, 0 ≤ Z σ) (hd : DependsOn Z (I : Set Site)ᶜ)
    (hx : Valid X) (hs : DependsOn X D)
    (hc : 1 ≤ C) (hb : PatchBound Z (rim I) C) :
    Change Z X (R X) (Real.sqrt (C * (2*ε))) :=
  ⟨h.valid _ hx,h.vacuum_bound hr ha he hx hs hc,
    h.extend hr ha he hz hn hd hx hs (zero_le_one.trans hc) hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
