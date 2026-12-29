module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Strips
import Mathlib.Tactic.Ring

/-! Free-state versions of the panel step and the iterated dual bound.
The attenuation and the iteration length are specified before choosing
the sites of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price

open NonGaussian MeasureTheory Filter Matrix
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
open Stress.Fixed.Construction.Displacement.Report.White.Price
open Length.Return (Active)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Gaussian (Table)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r n : ℕ} {E : Finset Site}

theorem panel_identity (hν : Active ν) (T : ℝ) (r : ℕ)
    (hE : E ⊆ band r) (a : ℤ) (σ : SpinConfiguration 2) :
    panel ν T r E σ ⬝ᵥ panel ν T r E (σ ∘ axisReflection 0 (2*a)) =
      (2*T^2 / boxSum ν (2*(3*r))) *
        ∑ x ∈ E, ∑ i : Fin 2,
          (σ x).val i * (σ (axisReflection 0 (2*a) x)).val i := by
  let τ : SpinConfiguration 2 := σ ∘ axisReflection 0 (2*a)
  let c := 2*T^2 / boxSum ν (2*(3*r))
  let F (x : Site) := ∑ i : Fin 2, (σ x).val i * (τ x).val i
  have hc : (Real.sqrt 2 * amplitude ν T r)^2 = c := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, amplitude, div_pow,
      Real.sq_sqrt (hν.boxSum_pos _).le]
    exact (mul_div_assoc _ _ _).symm
  have he (x : ↥(band r)) :
      (∑ i : Fin 2, panel ν T r E σ (x,i) * panel ν T r E τ (x,i)) =
      if x.val ∈ E then c * F x.val else 0 := by
    by_cases hx : x.val ∈ E
    · unfold F
      rw [ite_eq_left hx, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [panel, ite_eq_left hx, signal]
      ring
    · simp [panel,hx]
  have hf : (band r).filter (fun x => x ∈ E) = E := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hE h,h⟩⟩
  change panel ν T r E σ ⬝ᵥ panel ν T r E τ = c * ∑ x ∈ E, F x
  rw [dotProduct, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun x _ => he x).trans ?_
  refine (Finset.sum_coe_sort (band r) (fun x => if x ∈ E then c * F x else 0)).trans ?_
  rw [← Finset.sum_filter, hf, Finset.mul_sum]

theorem panel_step {r n : ℕ} (hν : Active ν)
    {T C : ℝ} {a : ℤ} {P E : Finset Site}
    (hd : Disjoint P E) (hE : E ⊆ band r) (hP : ∀ x ∈ P, x 0 ≤ a)
    (ht : ∀ x ∈ E, ((r/n:ℕ):ℤ) ≤ x 0-a ∧ x 0-a ≤ 2*((r/n:ℕ):ℤ))
    (hb : (∫ σ, Real.exp ((2*T^2 / boxSum ν (2*(3*r))) *
        ∑ x ∈ E, ∑ i : Fin 2, (σ x).val i * (σ (axisReflection 0 (2*a) x)).val i)
        ∂ν.toMeasure) ≤ C)
    {M : ℝ} {q : Table (Index r) → ℝ} (hq : Gap.Report.Test q M) :
    (∫ σ, Gaussian.smooth q (panel ν T r (P ∪ E) σ) ∂ν.toMeasure)^2 ≤
      C * ∫ σ, Gaussian.smooth (fun z => q z ^ 2) (panel ν T r P σ) ∂ν.toMeasure := by
  have hu (x : Site) (hx : x ∈ E) : a ≤ x 0 :=
    sub_nonneg.mp ((Int.natCast_nonneg _).trans (ht x hx).1)
  have hs := panel_slide hν hP hu (panel_continuous ν T r P) (panel_continuous ν T r E)
    (panel_dependsOn ν T r P) (panel_dependsOn ν T r E) hq
  rw [panel_union ν T r hd]
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · refine le_trans (le_of_eq ?_) hb
    exact integral_congr_ae (.of_forall fun σ => congrArg Real.exp (panel_identity hν T r hE a σ))
  · exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

variable {T D : ℝ}

theorem dominates {X : Finset Site}
    (h : Layered r n X) (hν : Active ν)
    (hD : 0 ≤ D) (hb : ∀ (a : ℤ) (E : Finset Site), E ⊆ band r →
      (∀ x ∈ E, ((r/n:ℕ):ℤ) ≤ x 0-a ∧ x 0-a ≤ 2*((r/n:ℕ):ℤ)) →
      (∫ σ, Real.exp ((2*T^2 / boxSum ν (2*(3*r))) *
        ∑ x ∈ E, ∑ i : Fin 2, (σ x).val i * (σ (axisReflection 0 (2*a) x)).val i)
        ∂ν.toMeasure) ≤ D) :
    Dominates ν.toMeasure (panel ν T r X) (12*n+1) (stripCost D (12*n+1)) := by
  obtain ⟨P,h₀,h₁,hs⟩ := h
  have aux (j : ℕ) (hj : j ≤ 12*n+1) :
      Dominates ν.toMeasure (panel ν T r (P j)) j (stripCost D j) := by
    induction j with
    | zero =>
      rw [h₀, panel_empty]
      exact dominates_zero ν.toMeasure (Index r)
    | succ j ih =>
      obtain ⟨a,E,he,hd,hE,hP,ht⟩ := hs j hj
      rw [he]
      refine Dominates.add (S := panel ν T r (P j)) (C := stripCost D j) (n := j) ?_ hD ?_
      · intro M q hq
        exact ih (by omega) hq
      · intro M q hq
        exact panel_step hν hd hE hP ht (hb a E hE ht) hq
  rw [← h₁]
  intro M q hq
  exact aux _ le_rfl hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price
end
