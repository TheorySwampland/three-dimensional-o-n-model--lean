module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Copy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Separation of the two copies of a group

Separation within each copy follows by isometry. Across the mirror a
single coordinate already pays the distance, including for the two
possible copies of the central insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {K L : Type} {n d : ℕ} {x y : Site} {i : Fin 3} {h : ℤ} {b : Bool}

theorem coordinate_distance (i : Fin 3) (h : (d : ℤ) ≤ |x i - y i|) :
    (d : ℝ) ≤ ‖x - y‖ := by
  have hi := norm_le_pi_norm (x - y) i
  rw [Pi.sub_apply,Int.norm_eq_abs] at hi
  exact (show (d : ℝ) ≤ |((x i - y i : ℤ) : ℝ)| by exact_mod_cast h).trans hi

def away (i : Fin 3) (h : ℤ) (d : ℕ) (b : Bool) (x : Site) : Prop :=
  if b then h + d ≤ x i else x i + d ≤ h

theorem across (hx : away i h d b x) (hy : away i h d b y) :
    (d : ℝ) ≤ ‖x - (Normal.axis i).mirror (2*h) y‖ := by
  apply coordinate_distance i
  rw [Normal.axis_mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
  cases b <;> simp [away] at hx hy
  · exact le_trans (by omega) (neg_le_abs _)
  · exact le_trans (by omega) (le_abs_self _)

theorem same_copy (i : Fin 3) (h : ℤ) (x y : Site) :
    ‖(Normal.axis i).mirror (2*h) x - (Normal.axis i).mirror (2*h) y‖ = ‖x-y‖ := by
  rw [← dist_eq_norm,← dist_eq_norm,((Normal.axis i).mirror_isometry _).dist_eq]

private theorem mirror_inside (hh : |h| ≤ 8 * (n : ℤ)) (hx : x ∈ box (16*n)) :
    (Normal.axis i).mirror (2*h) x ∈ box (100*n) := by
  rw [abs_le] at hh
  rw [box_mem_iff] at hx ⊢
  rw [Normal.axis_mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection]
  intro j
  have := hx j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    omega
  rw [Function.update_of_ne hj]
  omega

private theorem zero_inside (n : ℕ) : (0 : Site) ∈ box n := by
  simp [mem_box_norm]

/-- The separation scale is expressed as a number of lattice steps. -/
structure Spaced (n d : ℕ) (B : K → Block) : Prop where
  inside : ∀ k, (B k).sites ⊆ box (16*n)
  apart : Pairwise fun j k => ∀ x ∈ (B j).sites, ∀ y ∈ (B k).sites, (d : ℝ) ≤ ‖x-y‖
  origin : ∀ k, ∀ x ∈ (B k).sites, (d : ℝ) ≤ ‖x - 0‖

variable {B : K → Block}

theorem Spaced.restrict {J : Type} (hB : Spaced n d B) (f : J → K) (hf : Function.Injective f) :
    Spaced n d (B ∘ f) where
  inside j := hB.inside (f j)
  apart _ _ h := hB.apart (hf.ne h)
  origin j := hB.origin (f j)

structure Frame (n d : ℕ) (i : Fin 3) (h : ℤ) (b : Bool)
    (B : K → Block) (L : Type) : Prop where
  spaced : Spaced n d B
  pos : |h| ≤ 8 * (n : ℤ)
  block : ∀ k, ∀ x ∈ (B k).sites, away i h d b x
  mark : ∀ _ : L, away i h d b 0

namespace Frame

variable (H : Frame n d i h b B L)
include H

theorem inside (k : K ⊕ K) : (copies B i h k).sites ⊆ box (100*n) := by
  cases k with
  | inl k =>
    intro x hx
    have hz := (box_mem_iff _ _).mp (H.spaced.inside k hx)
    exact (box_mem_iff _ _).mpr fun j => by have := hz j; omega
  | inr k =>
    change ((B k).reflect i h).sites ⊆ _
    rw [Block.reflect_sites]
    exact Finset.image_subset_iff.mpr fun _ hx => mirror_inside H.pos (H.spaced.inside k hx)

theorem poles_inside (l : L ⊕ L) : poles L i h l ∈ box (100*n) := by
  cases l
  · exact zero_inside _
  · exact mirror_inside H.pos (zero_inside _)

theorem apart : Pairwise fun j k => ∀ x ∈ (copies B i h j).sites,
    ∀ y ∈ (copies B i h k).sites, (d : ℝ) ≤ ‖x - y‖ := by
  rintro (j | j) (k | k) hjk x hx y hy
  · exact H.spaced.apart (fun he => hjk (congrArg Sum.inl he)) x hx y hy
  · change y ∈ ((B k).reflect i h).sites at hy
    rw [Block.reflect_sites] at hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact across (H.block j x hx) (H.block k z hz)
  · change x ∈ ((B j).reflect i h).sites at hx
    rw [Block.reflect_sites] at hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [norm_sub_rev]
    exact across (H.block k y hy) (H.block j z hz)
  · change x ∈ ((B j).reflect i h).sites at hx
    change y ∈ ((B k).reflect i h).sites at hy
    rw [Block.reflect_sites] at hx hy
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    rw [same_copy]
    exact H.spaced.apart (fun he => hjk (congrArg Sum.inr he)) s hs t ht

theorem poles_apart [Subsingleton L] :
    Pairwise fun j k => (d : ℝ) ≤ ‖poles L i h j - poles L i h k‖ := by
  rintro (j | j) (k | k) hjk
  · exact (hjk (congrArg Sum.inl (Subsingleton.elim _ _))).elim
  · exact across (H.mark j) (H.mark k)
  · rw [norm_sub_rev]
    exact across (H.mark k) (H.mark j)
  · exact (hjk (congrArg Sum.inr (Subsingleton.elim _ _))).elim

theorem block_poles (k : K ⊕ K) (l : L ⊕ L) :
    ∀ x ∈ (copies B i h k).sites, (d : ℝ) ≤ ‖x - poles L i h l‖ := by
  rcases k with k | k
  · intro x hx
    rcases l with l | l
    · exact H.spaced.origin k x hx
    · exact across (H.block k x hx) (H.mark l)
  · change ∀ x ∈ ((B k).reflect i h).sites, _
    rw [Block.reflect_sites]
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rcases l with l | l
    · rw [norm_sub_rev]
      exact across (H.mark l) (H.block k y hy)
    · exact (H.spaced.origin k _ hy).trans_eq (same_copy i h y 0).symm

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
