module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Patch
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith

/-! Choose a radius avoiding all tangencies and all vertices. Every
remaining boundary point of a regular open circular region has one
of the two required local models. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

open scoped Classical

variable {K : Finset (ℂ × ℝ)}

def vertices (K : Finset (ℂ × ℝ)) : Set ℂ :=
  ⋃ i ∈ K, ⋃ j ∈ K.erase i, sphere i.1 i.2 ∩ sphere j.1 j.2

theorem vertices_finite (K : Finset (ℂ × ℝ)) : (vertices K).Finite := by
  refine K.finite_toSet.biUnion fun i _ => (K.erase i).finite_toSet.biUnion fun j hj => ?_
  exact finite_common (Finset.mem_erase.mp hj).1.symm

def excluded (K : Finset (ℂ × ℝ)) (c : ℂ) : Set ℝ :=
  (fun x => dist x c) '' vertices K ∪ ⋃ i ∈ K, (bad c i.1 i.2 : Set ℝ)

theorem excluded_finite (K : Finset (ℂ × ℝ)) (c : ℂ) : (excluded K c).Finite :=
  ((vertices_finite K).image _).union (K.finite_toSet.biUnion fun _ _ => Finset.finite_toSet _)

theorem isolated (h : frontier N ⊆ ⋃ i ∈ K, sphere i.1 i.2)
    (hz : z ∈ frontier N) (hn : z ∉ vertices K) :
    ∃ i ∈ K, z ∈ sphere i.1 i.2 ∧ ∃ ε : ℝ, 0 < ε ∧
      frontier N ∩ ball z ε ⊆ sphere i.1 i.2 := by
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (h hz)
  let L := ⋃ j ∈ K.erase i, sphere j.1 j.2
  have hl : IsClosed L := (K.erase i).finite_toSet.isClosed_biUnion fun _ _ => isClosed_sphere
  have hw : z ∈ Lᶜ := by
    intro ht
    obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.mp ht
    exact hn (mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,he,hz'⟩⟩)
  obtain ⟨a,ha,ht⟩ := isOpen_iff.mp hl.isOpen_compl z hw
  refine ⟨i,hi,he,a,ha,?_⟩
  intro x hx
  obtain ⟨j,hj,ht'⟩ := mem_iUnion₂.mp (h hx.1)
  by_cases hji : j = i
  · exact hji ▸ ht'
  exact (ht hx.2 (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,ht'⟩)).elim

theorem patch_at (hN : interior (closure N) = N) (hk : ∀ i ∈ K, 0 < i.2)
    (h : frontier N ⊆ ⋃ i ∈ K, sphere i.1 i.2) (hz : z ∈ frontier N)
    (hn : z ∉ vertices K) : Patch N z := by
  obtain ⟨i,hi,he,a,ha,ht⟩ := isolated h hz hn
  have hr := hk i hi
  have hp : 0 < i.2/8 := by linarith only [hr]
  refine classify hN hr (mem_sphere.mp he) hz (lt_min ha hp) ?_
    ((inter_subset_inter_right _ (ball_subset_ball (min_le_left ..))).trans ht)
  linarith only [min_le_right a (i.2/8),hr]

theorem crossing (h : Circles (frontier N)) (hN : interior (closure N) = N)
    (c : ℂ) (hd : 0 < d) : Nonempty (Crossing N c d) := by
  obtain ⟨K,hk,ht⟩ := h
  have hi : d/2 < 3*d/4 := by linarith only [hd]
  obtain ⟨ρ,hρ,hm⟩ := ((excluded_finite K c).countable.dense_compl ℝ).exists_between hi
  have he : ∀ i ∈ K, ρ ∉ bad c i.1 i.2 :=
    fun i h₁ h₂ => hρ (.inr (mem_iUnion₂.mpr ⟨i,h₁,h₂⟩))
  have hr : 0 < ρ := (half_pos hd).trans hm.1
  obtain ⟨a,b,ha,hb,Z,hz,hc⟩ := ((covered_finite he hr).mono ht).closed isClosed_frontier
  have hp : 0 < d/16 := by linarith only [hd]
  refine ⟨⟨ρ,hm,min a (d/16),⟨lt_min ha hp,?_⟩,b,hb,Z,
    fun z h => (hz z h).2,fun x hx hw => hc x hx (lt_min_iff.mp hw).1,?_⟩⟩
  · linarith only [min_le_right a (d/16),hd]
  intro z h
  exact patch_at hN hk ht (hz z h).1 fun he => hρ (.inl ⟨z,he,(hz z h).2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
