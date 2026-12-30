module

public import UniqueCFT.Geometry.Wedge.Conjugate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Operators which move smoothly in norm under a group of motions and stay in
a given algebra for small times. They form a star algebra which is stable
under the derivation and which preserves the smooth vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {M N : VonNeumannAlgebra H} {X Y : H →L[ℂ] H}

/-- A one-parameter group of motions. -/
structure Group (U : ℝ → Motion H) : Prop where
  zero : U 0 = 1
  add : ∀ s t, U (s + t) = U s * U t

/-- The moved operator. -/
def moved (U : ℝ → Motion H) (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := (U t).conjStarAlgEquiv X

theorem moved_apply (t : ℝ) (v : H) : moved U X t (U t v) = U t (X v) := by
  rw [moved,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,(U t).symm_apply_apply]

theorem Group.moved_zero (h : Group U) : moved U X 0 = X := by
  ext v
  rw [moved,h.zero]
  rfl

theorem Group.moved_add (h : Group U) (s t : ℝ) : moved U X (s + t) = moved U (moved U X t) s := by
  ext v
  simp only [moved,h.add,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rfl

/-- The vectors with a smooth orbit. -/
def orbit (U : ℝ → Motion H) : Submodule ℂ H where
  carrier := {v | ContDiff ℝ ∞ fun t => U t v}
  zero_mem' := by simpa only [Set.mem_ofPred_eq,map_zero] using contDiff_const
  add_mem' {v w} hv hw := by
    simpa only [Set.mem_ofPred_eq,map_add] using ContDiff.add hv hw
  smul_mem' c v hv := by
    simpa only [Set.mem_ofPred_eq,map_smul] using ContDiff.const_smul c hv

omit [CompleteSpace H] in
theorem mem_orbit {v : H} : v ∈ orbit U ↔ ContDiff ℝ ∞ fun t => U t v := Iff.rfl

/-- The smooth elements of an algebra. -/
def smooth (U : ℝ → Motion H) (N : VonNeumannAlgebra H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {X | ContDiff ℝ ∞ (moved U X) ∧ ∀ᶠ t in 𝓝 0, moved U X t ∈ N}
  mul_mem' {X Y} hX hY := by
    refine ⟨?_,?_⟩
    · have h : moved U (X * Y) = fun t => (moved U X t).comp (moved U Y t) :=
        funext fun t => map_mul (U t).conjStarAlgEquiv X Y
      rw [h]
      exact ((ContinuousLinearMap.compL ℂ H H H).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp
        (hX.1.prodMk hY.1)
    · filter_upwards [hX.2,hY.2] with t h₁ h₂
      rw [moved,map_mul]
      exact mul_mem h₁ h₂
  add_mem' {X Y} hX hY := by
    refine ⟨?_,?_⟩
    · have h : moved U (X + Y) = fun t => moved U X t + moved U Y t :=
        funext fun t => map_add (U t).conjStarAlgEquiv X Y
      rw [h]
      exact hX.1.add hY.1
    · filter_upwards [hX.2,hY.2] with t h₁ h₂
      rw [moved,map_add]
      exact add_mem h₁ h₂
  algebraMap_mem' c := by
    have h (t : ℝ) : moved U (algebraMap ℂ (H →L[ℂ] H) c) t = algebraMap ℂ (H →L[ℂ] H) c :=
      AlgHomClass.commutes (U t).conjStarAlgEquiv c
    refine ⟨?_,.of_forall fun t => ?_⟩
    · rw [funext h]
      exact contDiff_const
    · rw [h]
      exact N.toStarSubalgebra.algebraMap_mem c
  star_mem' {X} hX := by
    have h : moved U (star X) = fun t => star (moved U X t) :=
      funext fun t => map_star (U t).conjStarAlgEquiv X
    refine ⟨?_,?_⟩
    · rw [h]
      exact (starL' ℝ : (H →L[ℂ] H) ≃L[ℝ] (H →L[ℂ] H)).contDiff.comp hX.1
    · filter_upwards [hX.2] with t ht
      rw [h]
      exact star_mem ht

theorem mem_smooth : X ∈ smooth U N ↔
    ContDiff ℝ ∞ (moved U X) ∧ ∀ᶠ t in 𝓝 0, moved U X t ∈ N := Iff.rfl

theorem smooth_mono (h : M ≤ N) : smooth U M ≤ smooth U N :=
  fun _ hx => ⟨hx.1,hx.2.mono fun _ ht => h ht⟩

theorem Group.mem_of_smooth (h : Group U) (hX : X ∈ smooth U N) : X ∈ N := by
  rw [← h.moved_zero (X := X)]
  exact hX.2.self_of_nhds

/-- Smooth operators preserve the smooth vectors. -/
theorem smooth_orbit (hX : X ∈ smooth U N) {v : H} (hv : v ∈ orbit U) : X v ∈ orbit U := by
  have h : (fun t => U t (X v)) = fun t => moved U X t (U t v) :=
    funext fun t => (moved_apply t v).symm
  rw [mem_orbit,h]
  exact ((ContinuousLinearMap.id ℂ (H →L[ℂ] H)).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp
    (hX.1.prodMk (mem_orbit.mp hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
