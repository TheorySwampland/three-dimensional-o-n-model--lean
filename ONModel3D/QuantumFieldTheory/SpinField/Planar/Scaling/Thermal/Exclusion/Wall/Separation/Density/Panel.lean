module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Landing

/-! The panel lies on the original plane. All smaller downward
displacements fit into a single finite slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Shell.Slide (raw upper lower ratioCost)

variable {A : ℕ → Set Site} {K : ℕ → Finset Site} {P : ι → Pair} {D L : ι → Set Site}
    {i k : Fin 3} {n r b : ι → ℕ} {q : ℕ} {s z : ι → ℕ}

variable {x₀ y₀ : ι → Site} {a₀ a₁ a₂ a₃ : ι → ℤ} {B : ℝ}

/-- One horizontal side suffices to place the remote interval. -/
structure Layout (i k : Fin 3) (L A : Set Site) (n q b N : ℕ) : Prop where
  finite : L.Finite
  level : ∀ x ∈ L, x i = 0
  panel : ∀ x ∈ L, x k ≤ (q*n : ℕ)
  opening : ∀ x ∈ A, -((q*n : ℕ) : ℤ) ≤ x k
  width : 4*n ≤ b
  unit : gap n ≤ N

def strip (i : Fin 3) (n : ℕ) (L : Set Site) : Set Site :=
  ⋃ m ∈ Set.Iic (gap n), (down i m + ·) '' L

theorem strip_mem (i : Fin 3) {n m : ℕ} {x : Site} {L : Set Site}
    (hm : m ≤ gap n) (hx : x ∈ L) : down i m + x ∈ strip i n L :=
  Set.mem_iUnion₂.mpr ⟨m,hm,Set.mem_image_of_mem _ hx⟩

theorem strip_contains (i : Fin 3) (n : ℕ) (L : Set Site) : L ⊆ strip i n L := by
  intro x hx
  simpa [down] using strip_mem i (n := n) (Nat.zero_le _) hx

theorem Layout.region {n N b : ℕ} {L A : Set Site} (h : Layout i k L A n q b N) :
    (strip i n L).Finite ∧ strip i n L ⊆ upper i (-(gap n:ℤ)) ∩ lower i 0 := by
  refine ⟨(Set.finite_le_nat _).biUnion fun m _ => h.finite.image (down i m + ·),?_⟩
  intro x hx
  obtain ⟨m,hm,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
  change m ≤ gap n at hm
  change -(gap n:ℤ) ≤ (down i m + y) i ∧ (down i m + y) i ≤ 0
  rw [Pi.add_apply,down,Pi.single_eq_same,h.level y hy]
  omega

theorem Layout.side {n N b : ℕ} {L A : Set Site} (h : Layout i k L A n q b N)
    (hik : i ≠ k) : strip i n L ⊆ lower k (q*n:ℕ) := by
  intro x hx
  obtain ⟨m,_,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
  change (down i m + y) k ≤ _
  rw [Pi.add_apply,down,Pi.single_eq_of_ne hik.symm,zero_add]
  exact h.panel y hy

private theorem span (q n m : ℕ) (hn : m+1 ≤ n) :
    2*(q*n) < ((2*q+1)*(2*(m+1)))*(n/(m+1)) := by
  have h₁ : n < (m+1)*(n/(m+1)+1) := Nat.lt_mul_div_succ n (Nat.succ_pos m)
  have h₂ : 1 ≤ n/(m+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr
    (show 1*(m+1) ≤ n by simpa using hn)
  have h₃ : n ≤ 2 * (m+1) * (n/(m+1)) := by
    rw [mul_assoc]
    have h₄ := Nat.mul_le_mul_left (m+1) h₂
    rw [mul_one] at h₄
    rw [Nat.mul_add,Nat.mul_one] at h₁
    omega
  rw [mul_assoc (2*q+1),← mul_assoc 2 q n]
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 2*q < 2*q+1) (by omega : 0 < n)).trans_le
    (Nat.mul_le_mul_left _ h₃)

theorem Layout.lane {n N b m : ℕ} {L A : Set Site}
    (h : Layout i k L A n q b N) (hik : i ≠ k) (hn : m+1 ≤ n) :
    Lane i k L A (down i (gap (n/(m+1)))) (-(gap (n/(m+1)):ℤ))
      (-(gap (n/(m+1)):ℤ)) (n/(m+1)) ((2*q+1)*(2*(m+1))) b N := by
  have hu := (gap_mono (Nat.div_le_self n (m+1))).trans h.unit
  refine ⟨h.finite,?_,?_,(Nat.mul_le_mul_left 4 (Nat.div_le_self _ _)).trans h.width,
    ?_,down_mem _ hu⟩
  · intro x hx
    have he : (down i (gap (n/(m+1))) + x) i = -(gap (n/(m+1)):ℤ) := by
      rw [Pi.add_apply,down,Pi.single_eq_same,h.level x hx,add_zero]
    exact ⟨he.ge,he.le⟩
  · intro u hu' x hx ha
    have h₁ := h.opening _ ha
    rw [Pi.add_apply,off,Pi.sub_apply,down,Pi.single_eq_of_ne hik.symm,Pi.single_eq_same] at h₁
    have h₂ := h.panel x hx
    have h₃ := (span q n m hn).trans_le hu'
    omega
  · exact le_trans (le_trans (show n/(m+1) ≤ 2 * (n/(m+1)) by omega)
      (Nat.le_mul_of_pos_left _ Stress.Fixed.Shell.Slide.ratioCost_pos)) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
