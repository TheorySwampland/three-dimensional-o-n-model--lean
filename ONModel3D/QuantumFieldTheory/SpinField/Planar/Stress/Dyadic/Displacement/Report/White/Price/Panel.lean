module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-!
# A site panel at twice the original precision
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Critical NonGaussian MeasureTheory Filter Matrix
open Gaussian (Table)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

open Threshold (boxSum_pos)


variable {P E : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def panel (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (E : Finset Site) (σ : SpinConfiguration 2) (i : Index r) :=
  if i.1.val ∈ E then Real.sqrt 2 * signal ν T r σ i else 0

theorem panel_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ) :
    panel ν T r ∅ = 0 := by
  funext σ i
  simp [panel]

theorem panel_union (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (hd : Disjoint P E) :
    panel ν T r (P ∪ E) = panel ν T r P + panel ν T r E := by
  funext σ i
  by_cases hp : i.1.val ∈ P
  · have he := Finset.disjoint_left.mp hd hp
    simp [panel,hp,he]
  · simp [panel,hp]

theorem panel_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (E : Finset Site) : Continuous (panel ν T r E) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i.1.val ∈ E
  · simp only [panel, ite_eq_left hi]
    exact continuous_const.mul ((continuous_apply i).comp (continuous_signal ν T r))
  · simp only [panel, ite_eq_right hi]
    exact continuous_const

theorem panel_dependsOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (E : Finset Site) : DependsOn (panel ν T r E) (E : Set Site) := by
  intro σ τ h
  funext i
  by_cases hi : i.1.val ∈ E
  · simp only [panel, ite_eq_left hi, signal, h i.1.val hi]
  · simp only [panel, ite_eq_right hi]

theorem panel_off (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (σ : SpinConfiguration 2) (i : Index r) (hi : i.1.val ∉ E) :
    panel ν T r E σ i = 0 := ite_eq_right hi

theorem panel_dot (hν : IsFreeBoundaryState betaChi ν) (T : ℝ) (r : ℕ)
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
      Real.sq_sqrt (boxSum_pos hν _).le]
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
