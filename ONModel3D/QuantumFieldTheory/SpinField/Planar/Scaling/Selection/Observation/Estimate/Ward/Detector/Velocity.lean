module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Lattice

/-! # The exact magnetic velocity is a centered posterior response -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Construction Construction.Mesh
open Construction.Posterior (output)
open Construction.Mesh.Chain (Jet translation)
open Construction.Mesh.Chain.Detector (joint)
open Response.Probe (FiniteMoment)
open QFTInfra.Foundation
open scoped Classical

variable {I : Type} {n : ℕ} {μ : Grid.Law} {T : Grid.Table I}
    {x : Fin n → Site} {l : Fin n → Fin 2} {a : Spacing} {J : Jet}

def shifted (x : Fin n → Site) (l : Fin n → Fin 2) (k : Fin n) (b : Fin 3) (d : ℤ) :
    Observable := fun ω => ∏ j, (ω ((x + Estimate.step k b d) j)).val (l j)

theorem shifted_eq (x : Fin n → Site) (l : Fin n → Fin 2) (k : Fin n)
    (b : Fin 3) (d : ℤ) (ω : SpinConfiguration 2) :
    shifted x l k b d ω =
      site (x k + Pi.single b d) (l k) ω *
        ∏ j ∈ Finset.univ.erase k, site (x j) (l j) ω := by
  rw [shifted,← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun j hj => ?_)
  · simp [Estimate.step,site]
  simp [Estimate.step,site,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]

def term (x : Fin n → Site) (l : Fin n → Fin 2) (k : Fin n) (b : Fin 3) : Observable :=
  fun ω => ((x k b:ℝ)/2) * (shifted x l k b 1 ω - shifted x l k b (-1) ω)

theorem term_eq (μ : Grid.Law) (x : Fin n → Site) (l : Fin n → Fin 2)
    (k : Fin n) (b : Fin 3) :
    Integrable (term x l k b) μ.toMeasure ∧
    (∫ ω, term x l k b ω ∂μ.toMeasure) = displacement μ l k b x := by
  have hi (d : ℤ) : Integrable (shifted x l k b d) μ.toMeasure :=
    (continuous_spinProduct (N := 2) l (x + Estimate.step k b d)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine ⟨((hi 1).sub (hi (-1))).const_mul _,?_⟩
  unfold term
  rw [integral_const_mul,integral_sub (hi 1) (hi (-1))]
  rfl

theorem picked_marked (T : Grid.Table I) (l : Fin n → Fin 2) (k : Fin n)
    (hv : J (point a (x k)) = translation (point a (x k))) (ω : SpinConfiguration 2) :
    picked (marked T a x) J (marks I l) k ω = ∑ b, term x l k b ω := by
  rw [picked,marked_change T l k hv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change point a (x k) b * increment a (x k) b (l k) ω *
      (∏ j ∈ Finset.univ.erase k, site (x j) (l j) ω) = _
  rw [term,shifted_eq,shifted_eq,increment,point]
  have ha : 0 < a.val := a.property
  field_simp

variable [Fintype I]

theorem position_velocity (hT : FiniteMoment μ T) (l : Fin n → Fin 2) (c : ℝ)
    (hv : ∀ k, J (point a (x k)) = translation (point a (x k))) :
    let f := position (marked T a x) J μ (marks I l) c
    Integrable f (joint μ (I ⊕ Fin n)).toMeasure ∧
      (∫ p, f p ∂(joint μ (I ⊕ Fin n)).toMeasure) = velocity μ l x := by
  obtain ⟨hi,he⟩ := position_eq (marked_moment hT a x) J (marks I l) c
  refine ⟨hi,he.trans (Finset.sum_congr rfl fun k _ => ?_)⟩
  simp only [picked_marked T l k (hv k)]
  rw [integral_finsetSum _ (fun b _ => (term_eq μ x l k b).1)]
  exact Finset.sum_congr rfl fun b _ => (term_eq μ x l k b).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector
end
