module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Transfer
import all ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The combination of four partition functions of a cuboid is an
information between true spins, with the faces of the cuboid known.
So its moments grow slowly, and stay bounded in the free cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Stress.Fixed.Construction.Displacement.Report
open Chain.Scale.Report.Gain.Carrier (mixed cuboid)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {a b x : Site}

/-- The six closed faces. -/
@[expose] def faces (a b : Site) : Finset Site :=
  (univ : Finset (Fin 3)).biUnion fun j => Layer.rect (a,Function.update b j (a j)) ∪ Layer.rect (Function.update a j (b j),b)

private theorem mem_faces (h : ∀ j, a j ≤ b j) : x ∈ faces a b ↔ (∀ i, a i ≤ x i ∧ x i ≤ b i) ∧ ∃ j, x j = a j ∨ x j = b j := by
  have hr (e : Site × Site) : x ∈ Layer.rect e ↔ ∀ i, e.1 i ≤ x i ∧ x i ≤ e.2 i := by
    simp only [Layer.rect,Fintype.mem_piFinset,mem_Icc]
  simp only [faces,mem_biUnion,mem_univ,true_and,mem_union,hr]
  constructor
  · rintro ⟨j,hj | hj⟩
    · refine ⟨fun i => ⟨(hj i).1,?_⟩,j,.inl ?_⟩
      · have := (hj i).2
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self] at this
          exact this.trans (h i)
        · rwa [Function.update_of_ne hi] at this
      · have := hj j
        rw [Function.update_self] at this
        omega
    · refine ⟨fun i => ⟨?_,(hj i).2⟩,j,.inr ?_⟩
      · have := (hj i).1
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self] at this
          exact (h i).trans this
        · rwa [Function.update_of_ne hi] at this
      · have := hj j
        rw [Function.update_self] at this
        omega
  · rintro ⟨hx,j,hj | hj⟩
    · refine ⟨j,.inl fun i => ⟨(hx i).1,?_⟩⟩
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self,hj]
      · rw [Function.update_of_ne hi]
        exact (hx i).2
    · refine ⟨j,.inr fun i => ⟨?_,(hx i).2⟩⟩
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self,hj]
      · rw [Function.update_of_ne hi]
        exact (hx i).1

private theorem mem_cuboid : x ∈ cuboid a b ↔ ∀ i, a i < x i ∧ x i < b i := by
  simp only [cuboid,Fintype.mem_piFinset,mem_Ioo]

private theorem ends {N : Finset Site} (h : x ∈ neighborhood N) :
    x ∈ N ∨ ∃ y ∈ N, ∃ k : Fin 3, x = y + Pi.single k 1 ∨ y = x + Pi.single k 1 := by
  rw [neighborhood,mem_union,mem_union,mem_image,mem_image] at h
  rcases h with h | ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
  · exact .inl h
  · rcases mem_incident.mp he with h | h
    · exact .inl h
    · exact .inr ⟨_,h,e.2,.inr rfl⟩
  · rcases mem_incident.mp he with h | h
    · exact .inr ⟨_,h,e.2,.inl rfl⟩
    · exact .inl h

private theorem closed (h : ∀ j, a j ≤ b j) : neighborhood (cuboid a b) ⊆ faces a b ∪ cuboid a b := by
  intro x hx
  rw [mem_union,mem_faces h,mem_cuboid]
  have hc : ∀ i, a i ≤ x i ∧ x i ≤ b i := by
    rcases ends hx with h₁ | ⟨y,h₁,k,h₂ | h₂⟩
    · exact fun i => by have := mem_cuboid.mp h₁ i; omega
    · intro i
      have := mem_cuboid.mp h₁ i
      rw [h₂,Pi.add_apply]
      by_cases hi : i = k
      · subst hi; rw [Pi.single_eq_same]; omega
      · rw [Pi.single_eq_of_ne hi]; omega
    · intro i
      have := mem_cuboid.mp h₁ i
      rw [h₂,Pi.add_apply] at this
      by_cases hi : i = k
      · subst hi; rw [Pi.single_eq_same] at this; omega
      · rw [Pi.single_eq_of_ne hi] at this; omega
  by_cases hj : ∃ j, x j = a j ∨ x j = b j
  · exact .inl ⟨hc,hj⟩
  · right
    push Not at hj
    exact fun i => by have := hc i; have := hj i; omega

theorem mixed_info (hν : IsFreeBoundaryState betaChi ν) {A C : Finset Site} (h : ∀ j, a j ≤ b j) (hA : A ⊆ cuboid a b)
    (hC : C ⊆ cuboid a b) (hd : Disjoint A C) (hs : Apart A C) (σ : Ω) : mixed (cuboid a b) A C σ = info ν (faces a b) C A σ := by
  let B := cuboid a b
  let J := faces a b
  have hJ : Disjoint J B := disjoint_left.mpr fun x hx hx' => by
    obtain ⟨_,j,hj⟩ := (mem_faces h).mp hx
    have := mem_cuboid.mp hx' j
    omega
  have k₁ : known ν J A σ = cond B A σ :=
    known_local (inRegion_of_gibbs (free_isGibbs hν) _) hA hJ (closed h) σ
  have k₂ : known ν (J ∪ C) A σ = cond (B \ C) A σ := by
    refine known_local (inRegion_of_gibbs (free_isGibbs hν) _) (subset_sdiff.mpr ⟨hA,hd⟩)
      (disjoint_union_left.mpr ⟨hJ.mono_right sdiff_subset,disjoint_sdiff⟩) ?_ σ
    intro x hx
    have hx := closed h (Layer.Ramp.neighbors sdiff_subset hx)
    simp only [mem_union,mem_sdiff] at hx ⊢
    tauto
  rw [mixed_eq hA hC hs,info,k₁,k₂,Real.log_div (cond_pos ..).ne' (cond_pos ..).ne']

private theorem apart_of_gap {A C : Finset Site} {z : Site} {R r : ℕ} (hr : 1 ≤ r) (hA : A ⊆ move z (box R))
    (hC : Disjoint C (move z (box (R+r)))) : Apart A C := by
  refine disjoint_left.mpr fun e h₁ h₂ => ?_
  have near {x : Site} (hx : x ∈ A) (i : Fin 3) : -(R:ℤ) ≤ x i - z i ∧ x i - z i ≤ R := by
    have h := hA hx
    rw [← add_sub_cancel z x,mem_move,mem_box_iff] at h
    exact h i
  have far {y : Site} (hy : y ∈ C) : ∃ i, ¬ (-((R+r : ℕ):ℤ) ≤ y i - z i ∧ y i - z i ≤ (R+r : ℕ)) := by
    have h := disjoint_left.mp hC hy
    rw [← add_sub_cancel z y,mem_move,mem_box_iff] at h
    exact not_forall.mp h
  have hu (i : Fin 3) : 0 ≤ (Pi.single e.2 1 : Site) i ∧ (Pi.single e.2 1 : Site) i ≤ 1 := by
    by_cases hi : i = e.2
    · subst hi; rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hi]; omega
  have ht (i : Fin 3) : target e i = e.1 i + (Pi.single e.2 1 : Site) i := rfl
  rcases mem_incident.mp h₂ with hy | hy <;> obtain ⟨i,hi⟩ := far hy <;> have := hu i <;>
    rcases mem_incident.mp h₁ with hx | hx <;> have := near hx i <;> simp only [ht] at * <;> omega

/-- Slow growth of the moments, uniform in the cuboid. -/
theorem mixed_grows (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) : ∃ B : ℕ, 1 ≤ B ∧ ∀ (a b z : Site) (A C : Finset Site) (R r : ℕ),
    1 ≤ r → R ≤ K*r → A ⊆ cuboid a b → C ⊆ cuboid a b → A ⊆ move z (box R) → Disjoint C (move z (box (R+r))) →
      Grows ν B (mixed (cuboid a b) A C) := by
  classical
  obtain ⟨B,hB,h⟩ := info_moment hν K
  refine ⟨B,hB,fun a b z A C R r hr hR hA hC hz hz' k hk => ?_⟩
  have hd : Disjoint A C := (hz'.mono_right (hz.trans (map_subset_map.mpr (Critical.Cut.box_subset (Nat.le_add_right R r))))).symm
  by_cases hab : ∀ j, a j ≤ b j
  · simp only [mixed_info hν hab hA hC hd (apart_of_gap hr hz hz')]
    refine h k hk z _ A C R r hr hR ⟨univ.image fun p : Fin 3 × Bool => if p.2 then (a,Function.update b p.1 (a p.1))
      else (Function.update a p.1 (b p.1),b),card_image_le.trans (by simp),?_⟩ hz hz' ?_
    · ext x
      simp only [faces,mem_biUnion,mem_univ,true_and,mem_union,mem_image]
      constructor
      · rintro ⟨j,hj | hj⟩
        · exact ⟨_,⟨(j,true),rfl⟩,hj⟩
        · exact ⟨_,⟨(j,false),rfl⟩,hj⟩
      · rintro ⟨_,⟨⟨j,_ | _⟩,rfl⟩,hj⟩
        · exact ⟨j,.inr hj⟩
        · exact ⟨j,.inl hj⟩
    · refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨_,j,hj⟩ := (mem_faces hab).mp hx
      have := mem_cuboid.mp (hA hx') j
      omega
  · have he : cuboid a b = ∅ := by
      obtain ⟨j,hj⟩ := not_forall.mp hab
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := mem_cuboid.mp hx j
      omega
    have h₀ (σ : Ω) : mixed (cuboid a b) A C σ = 0 := by
      simp only [mixed,he,empty_sdiff]
      ring
    simp only [h₀,abs_zero,zero_pow (Nat.one_le_iff_ne_zero.mp hk),integral_zero]
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
