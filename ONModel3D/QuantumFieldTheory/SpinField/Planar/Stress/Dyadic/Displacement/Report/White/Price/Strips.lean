module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Layered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection

/-!
# The same dual moment bound for both alternating panels
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Critical NonGaussian MeasureTheory Filter Matrix
open Gaussian (Table)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology



variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T D : ℝ}

def stripCost (D : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => D ^ ((2:ℕ)^j) * stripCost D j

theorem stripCost_nonneg (hD : 0 ≤ D) (j : ℕ) : 0 ≤ stripCost D j := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih => exact mul_nonneg (pow_nonneg hD _) ih

theorem Layered.dominates {r n : ℕ} {X : Finset Site}
    (h : Layered r n X) (hν : IsFreeBoundaryState betaChi ν)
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

theorem strips (hν : IsFreeBoundaryState betaChi ν) (h : Reflection.Control ν T) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ 0 ≤ C ∧ ∀ᶠ r : ℕ in atTop,
      ∃ X ⊆ band r, Dominates ν.toMeasure (panel ν T r X) N C ∧
        Dominates ν.toMeasure (panel ν T r (band r \ X)) N C := by
  obtain ⟨n,D,hn,hD,hb⟩ := h
  refine ⟨12*n+1, stripCost D (12*n+1), by omega, stripCost_nonneg hD.le _, ?_⟩
  filter_upwards [hb, eventually_ge_atTop n] with r hb hr
  obtain ⟨X,hX,h₁,h₂⟩ := layers hn hr
  exact ⟨X,hX,h₁.dominates hν hD.le hb,h₂.dominates hν hD.le hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
