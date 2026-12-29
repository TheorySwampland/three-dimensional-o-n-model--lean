module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Step

/-! Uniform half-plane bounds along the detour, with one constant for all
rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Move
open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

variable {β : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem ready (ht : Current.BoundedTwist)
    (K T : Type) [Fintype K] [Fintype T] (L J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ n m : ℕ, 64 ≤ m → m ≤ n →
      ∀ (D : K → Finset LatticeBond) (A : K → Finset Site), Pack L J n m D A →
      ∀ (E : T → Finset LatticeBond) (B : T → Finset Site), Pack L J n m E B →
      ∀ f, Test n f → ∀ M : ℝ, Real.exp (C*((n:ℝ)/m)^2) ≤ M →
        Ready L n m M (support A) ((box n : Set Site) ∪ support B)
          (moment ν (word β ν D) (f * word β ν E)) := by
  obtain ⟨C,hC,hhigh⟩ := reflect_bound ht K (L + travel L) J (wall L)
  obtain ⟨C',_,hlow⟩ := reflect_bound ht T L J (wall L)
  refine ⟨max C C',hC.trans_le (le_max_left _ _),?_⟩
  intro β ν hν n m hm hmn D A hD E B hE f hf M hM p _ _ v N hv
  have hr := hν.reflected
  obtain ⟨h, hh, hh', hu, hl⟩ := hv.levels
  have hm₁ : Transfer.reflect N ν.toMeasure h (shift v (word β ν D)) (shift v
      (word β ν D)) ≤ M := by
    have hg : ∀ k, ∀ x ∈ (A k).image (v+·), h + m ≤ N.ht x := by
      intro k x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact hu y (Set.mem_iUnion.mpr ⟨k,hy⟩)
    rw [← show word β ν (moved D v) = shift v (word β ν D) from funext (word_move hν D v)]
    refine (hhigh β ν hν n m hm hmn _ _ (hD.shift hv.inside) N hv.cubic h hh (.inl hg)).trans ?_
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sq_nonneg _))) hM
  have hm₂ : Transfer.reflect N ν.toMeasure (h - 2*p) (f * word β ν E) (f * word β ν E) ≤ M := by
    have hg : ∀ k, ∀ x ∈ B k, N.ht x ≤ h - 2*p - m := fun k x hx =>
      hl x (.inr (Set.mem_iUnion.mpr ⟨k,hx⟩))
    refine (reflect_test_le ν hf E N (h - 2*p)).trans
      ((hlow β ν hν n m hm hmn E B hE N hv.cubic _ hh' (.inr hg)).trans ?_)
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _))) hM
  have ha : ((v+·) '' support A) ⊆ {x | h ≤ N.ht x} := by
    rintro _ ⟨x,hx,rfl⟩
    exact le_trans (le_add_of_nonneg_right (Int.natCast_nonneg m)) (hu x hx)
  have hb : (box n : Set Site) ∪ support B ⊆ {y | N.ht y ≤ h - 2*p} :=
    fun y hy => (hl y hy).trans (sub_le_self _ (Int.natCast_nonneg _))
  obtain ⟨P,hP,hbP,he⟩ := interpolate hr N (show 0 < n by omega)
    ((finite_support A).image _) ((box n).finite_toSet.union (finite_support B))
    ha hb ((Pack.local_word hD ν).shift_image hr v) (Pack.local_test hE ν hf) hm₁ hm₂
  refine ⟨P,hP,hbP,?_⟩
  intro j hj
  simpa only [moment,QFTInfra.LatticeMaximalCorrelation.shift_shift] using he j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move
end
