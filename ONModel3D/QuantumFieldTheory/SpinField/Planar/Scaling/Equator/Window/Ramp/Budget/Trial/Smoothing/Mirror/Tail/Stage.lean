module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Geometry

/-! # Reading the whole observed set as a single exploration stage -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)
open Classical

variable {A U B Λ : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Stress.Fixed.Gap.Arm.Tail (Stage)
open Stress.Fixed.Gap
open WallGate WallGate.Angle

variable {s : ℕ} {M : ℝ}

/-- Put every bond of A into the retained part of a single stage. -/
def full (A B : Finset Site) (s : ℕ) (i : Fin 2) : Stage :=
  ⟨s,0,i,A,B⟩

theorem full_record (hs : A ⊆ box s) (ω : BondState A) :
    Band.record s 0 ω = ω := by
  have ha := hs.trans (Band.Bridge.box_mono (show s ≤ 2*s by omega))
  funext i e
  have h := XY.Current.mem_internal.mp e.property
  have hkeep : Band.retain s 0 e.val.1 (target e.val) := .inl ⟨ha h.1,ha h.2⟩
  rw [Band.record,ite_eq_left hkeep]

theorem full_good (hs : A ⊆ box s) (ha : A ⊆ Λ)
    (hb : ∀ x ∈ A, x ∉ B → ∀ y ∈ Λ, dist x y ≤ 1 → y ∈ A)
    (i : Fin 2) : (full A B s i).Good A Λ := by
  have h := hs.trans (Band.Bridge.box_mono (show s ≤ 2*s by omega))
  exact ⟨Finset.Subset.refl _,ha,fun x hx y hy => .inl ⟨h hx,h hy⟩,
    fun _ hx _ hy _ => iff_of_true hx hy, hb⟩

theorem full_link (hs : A ⊆ box s) :
    (full A B s i).link ω x y ↔ connected ω i x y := by
  simp only [Stage.link,full,full_record hs ω]

theorem active_le (hs : A ⊆ box s) (hu : U ⊆ A) (ω : BondState A) (i : Fin 2) :
    (active U B ω i).card ≤ ((full A B s i).arms A U ω).card := by
  let m := full A B s i
  apply Finset.card_le_card_of_injOn (m.name ω)
  · intro x hx
    obtain ⟨h,z,hz,he⟩ := active_reaches hx
    have hs' : m.link ω x z := (full_link hs).mpr he
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨hu h,h⟩,z,hz,hs'⟩,rfl⟩
  intro x hx y hy he
  exact active_distinct hx hy ((full_link (B := B) hs).mp (Stage.link_of_name_eq he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail
end
