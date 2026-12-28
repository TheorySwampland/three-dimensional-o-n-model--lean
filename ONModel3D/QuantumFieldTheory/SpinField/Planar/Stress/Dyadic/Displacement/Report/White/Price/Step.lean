module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Slide

/-!
# Adding a separated panel
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Critical NonGaussian MeasureTheory Filter Matrix
open Gaussian (Table)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology



variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem panel_step {r n : ℕ} (hν : IsFreeBoundaryState betaChi ν)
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
  have hs := slide hν hP hu (panel_continuous ν T r P) (panel_continuous ν T r E)
    (panel_dependsOn ν T r P) (panel_dependsOn ν T r E) hq
  rw [panel_union ν T r hd]
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · refine le_trans (le_of_eq ?_) hb
    exact integral_congr_ae (.of_forall fun σ => congrArg Real.exp (panel_dot hν T r hE a σ))
  · exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
