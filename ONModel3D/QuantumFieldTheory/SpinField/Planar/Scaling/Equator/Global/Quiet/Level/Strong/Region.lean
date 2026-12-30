module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Complement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Support
public import UniqueCFT.Entropy.Planar.Net
public import UniqueCFT.Entropy.WordMatrixUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! The local action on a finite spin layer is a full matrix factor.
Its commutant acts on the complementary sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Equator.Loop.Time.Light
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {α : Type*} [DecidableEq α] {s t U : Finset α}
open scoped Matrix.Norms.L2Operator

abbrev LatticeSpace (U : Finset α) := EuclideanSpace ℂ (Pattern U)

def Region (_hs : s ⊆ U) : VonNeumannAlgebra (LatticeSpace U) :=
  UniqueCFT.Entropy.Planar.dual
    (Set.range (Wave.onRegion (Finset.sdiff_subset : U \ s ⊆ U)))

namespace Region

variable {Y : LatticeSpace U →L[ℂ] LatticeSpace U}

theorem basic (hs : s ⊆ U) (X : Matrix (Pattern s) (Pattern s) ℂ) :
    Wave.onRegion hs X ∈ Region hs := by
  apply UniqueCFT.Entropy.Planar.mem_dual.mpr
  intro y hy
  have hr : y ∈ Set.range (Wave.onRegion (Finset.sdiff_subset : U \ s ⊆ U)) := by
    rcases hy with h | ⟨z,hz⟩
    · exact h
    refine ⟨star z,?_⟩
    rw [← Edge.regionHom_apply,map_star,Edge.regionHom_apply,hz,star_star]
  obtain ⟨z,rfl⟩ := hr
  exact (Wave.disjoint_commute disjoint_sdiff_self_right hs Finset.sdiff_subset X z).eq.symm

theorem mem_iff (hs : s ⊆ U) :
    Y ∈ Region hs ↔ ∃ X : Matrix (Pattern s) (Pattern s) ℂ, Y = Wave.onRegion hs X := by
  refine ⟨fun h => ?_,by rintro ⟨X,rfl⟩; exact basic hs X⟩
  have hh := Recover.complement (Finset.sdiff_subset : U \ s ⊆ U) Y
    (fun X => (UniqueCFT.Entropy.Planar.mem_dual.mp h _
      (.inl (Set.mem_range_self X))).symm)
  have he : U \ (U \ s) = s := by
    ext a
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨h₁,h₂⟩ => Classical.byContradiction fun hn => h₂ ⟨h₁,hn⟩,
      fun ha => ⟨hs ha,fun h => h.2 ha⟩⟩
  exact (show ∀ (r : Finset α) (hr : r ⊆ U), r = s →
      (∃ X : Matrix (Pattern r) (Pattern r) ℂ, Y = Wave.onRegion hr X) →
      ∃ X : Matrix (Pattern s) (Pattern s) ℂ, Y = Wave.onRegion hs X from
    by rintro _ _ rfl h; exact h) _ _ he hh

theorem commutant (hs : s ⊆ U) :
    (Region hs).commutant = Region (Finset.sdiff_subset : U \ s ⊆ U) := by
  apply le_antisymm
  · intro Y hY
    exact (mem_iff _).mpr (Recover.complement hs Y (fun X =>
      (VonNeumannAlgebra.mem_commutant_iff.mp hY _ (basic hs X)).symm))
  intro Y hY
  obtain ⟨y,rfl⟩ := (mem_iff _).mp hY
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro X hX
  obtain ⟨x,rfl⟩ := (mem_iff hs).mp hX
  exact (Wave.disjoint_commute disjoint_sdiff_self_right hs Finset.sdiff_subset x y).eq

theorem mono {hs : s ⊆ U} {ht : t ⊆ U} (h : s ⊆ t) : Region hs ≤ Region ht := by
  intro Y hY
  obtain ⟨y,rfl⟩ := (mem_iff hs).mp hY
  exact (mem_iff ht).mpr (Wave.enlarge h ht y)

theorem apart {hs : s ⊆ U} {ht : t ⊆ U} (h : Disjoint s t) : Apart (Region hs) (Region ht) := by
  rw [Apart,commutant]
  exact mono fun _ hi => Finset.mem_sdiff.mpr ⟨hs hi,Finset.disjoint_left.mp h hi⟩

def matrixEquiv (hs : s ⊆ U) :
    Matrix (Pattern s) (Pattern s) ℂ ≃⋆ₐ[ℂ] (Region hs).toStarSubalgebra := by
  let p := (Edge.regionHom hs).codRestrict (Region hs).toStarSubalgebra
    (fun X => by rw [Edge.regionHom_apply]; exact basic hs X)
  refine StarAlgEquiv.ofBijective p ⟨?_,?_⟩
  · intro x y h
    have he : Edge.regionHom hs x = Edge.regionHom hs y := congrArg Subtype.val h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← Edge.norm_onRegion hs,← Edge.regionHom_apply,map_sub,he,sub_self,norm_zero]
  intro x
  obtain ⟨y,hy⟩ := (mem_iff hs).mp x.property
  refine ⟨y,Subtype.ext ?_⟩
  exact (Edge.regionHom_apply hs y).trans hy.symm

theorem matrixEquiv_apply (hs : s ⊆ U) (X : Matrix (Pattern s) (Pattern s) ℂ) :
    (matrixEquiv hs X).val = Wave.onRegion hs X :=
  Edge.regionHom_apply hs X

def chart (hs : s ⊆ U) : Chart (Region hs) (Fintype.card (Pattern s)) :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ (Fintype.equivFin (Pattern s)).symm).trans (matrixEquiv hs)

theorem factor (hs : s ⊆ U) : Factor (Region hs) :=
  ⟨_,Fintype.card_ne_zero,⟨chart hs⟩⟩

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
