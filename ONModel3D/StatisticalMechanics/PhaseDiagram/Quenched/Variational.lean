module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Pressure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Classification

/-! Reduction of the classification in dimensions N ≥ 4 to the
variational formula of continuity/quenched.md (1) and compactness of
the one-site marginals, continuity/marginal.md, line 59.
Only the diagonal sequence of finite pressures used in that proof
is required. The offset is independent of the chosen state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

open Set Length

variable {N : ℕ+} {β : ℝ}

namespace Perturbation

theorem continuous_value (P : Perturbation N) (x : ℝ) :
    Continuous (P.value (β := β) x) := by
  simp_rw [show P.value (β := β) x = fun ν : Family N β =>
    x * coord P.i ν + P.δ * coord P.j ν +
      ∑ k, P.c k * logTilt ν.val.toMeasure (fun σ => P.mark (some k) (σ 0)) from
        funext (P.value_apply x)]
  refine (((coord_continuous _).const_mul _).add
    ((coord_continuous _).const_mul _)).add (continuous_finsetSum _ fun k _ => ?_)
  let f (σ : SpinConfiguration N) := P.mark (some k) (σ 0)
  have hf : Continuous f := (P.continuous_mark _).comp (continuous_apply _)
  have hv : Continuous (fun ν : Family N β => ∫ σ, Real.exp (f σ) ∂ν.val.toMeasure) :=
    (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,hf.rexp⟩ : C(SpinConfiguration N,ℝ))).comp continuous_subtypeVal
  exact (hv.log fun _ => (integral_exp_pos
    (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))).ne').const_mul _

theorem isCompact_value [CompactMarginals N β] (P : Perturbation N) (x : ℝ) :
    IsCompact (range (P.value (β := β) x)) := by
  let : TopologicalSpace (Family N β) := pointTopology N β
  let : CompactSpace (Family N β) := compact_pointTopology CompactMarginals.compact
  apply isCompact_range
  simp_rw [show P.value (β := β) x = fun ν : Family N β =>
    x * coord P.i ν + P.δ * coord P.j ν +
      ∑ k, P.c k * logTilt ν.val.toMeasure (fun σ => P.mark (some k) (σ 0)) from
        funext (P.value_apply x)]
  refine (((continuous_pointCoord _).const_mul _).add
    ((continuous_pointCoord _).const_mul _)).add (continuous_finsetSum _ fun k _ => ?_)
  have hv := continuous_pointReading (β := β) (fun v => Real.exp (P.mark (some k) v))
    (P.continuous_mark _).rexp
  have hf : Continuous (fun σ : SpinConfiguration N => P.mark (some k) (σ 0)) :=
    (P.continuous_mark _).comp (continuous_apply 0)
  exact (hv.log fun _ => (integral_exp_pos
    (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))).ne').const_mul _

theorem optimum_sub [CompactMarginals N β] (P : Perturbation N) (x a : ℝ) :
    sSup (range (markedValue (familyLaw (N := N) (β := β)) (coord P.i) (height P.j)
      P.δ a P.c P.V x)) = P.optimum β x - a := by
  obtain ⟨ν,hν⟩ := exists_ergodic_gibbs N β
  let _ : Nonempty (Family N β) := ⟨⟨ν,hν⟩⟩
  have hb := (P.isCompact_value (β := β) x).bddAbove
  have he (ρ : Family N β) :
      markedValue familyLaw (coord P.i) (height P.j) P.δ a P.c P.V x ρ = P.value x ρ - a := by
    rw [value,markedValue,markedValue,sub_zero]
  rw [funext he]
  exact ((OrderIso.subRight a).map_ciSup hb).symm

theorem le_optimum [CompactMarginals N β] (P : Perturbation N) (x : ℝ)
    (ν : Family N β) : P.value x ν ≤ P.optimum β x :=
  le_csSup (P.isCompact_value x).bddAbove (mem_range_self _)

theorem exists_optimum [CompactMarginals N β] (P : Perturbation N) (x : ℝ) :
    ∃ ν : Family N β, P.value x ν = P.optimum β x := by
  obtain ⟨ν,hν⟩ := exists_ergodic_gibbs N β
  exact (P.isCompact_value (β := β) x).sSup_mem
    (show (range _).Nonempty from ⟨_,mem_range_self (⟨ν,hν⟩ : Family N β)⟩)

end Perturbation

def Formula (N : ℕ+) (β : ℝ) : Prop :=
  ∀ P : Perturbation N, P.Admissible → ∀ x : ℝ, 0 < x →
    Tendsto (fun n => P.quotient β (dyadicProjection (outer n)) (rate n) x) atTop
      (𝓝 (P.optimum β x))

theorem Formula.hasMarks [CompactMarginals N β] (h : Formula N β) (hβ : 0 < β)
    {a b i j : Fin N} (hab : a ≠ b) (hij : i ≠ j)
    (hi : i ≠ a ∧ i ≠ b) (hj : j ≠ a ∧ j ≠ b) : HasMarks β i j := by
  intro δ q c V hc hv hk
  let P : Perturbation N := ⟨i,j,δ,c,V,hc,hv⟩
  have hP : P.Admissible := hk
  let f (n : ℕ) (t : ℝ) := P.quotient β (dyadicProjection (outer n)) (rate n) (Real.sqrt t) - q
  refine concaveOn_of_tendsto (F := f) (l := atTop) ?_ ?_
  · filter_upwards [P.eventually_valid_rate] with n hn
    exact (P.concaveOn_quotient hβ.le (dyadicProjection (outer n)) hn hP hab hij hi hj).sub
      (convexOn_const q (convex_Ioi _))
  · intro t ht
    have he := P.optimum_sub (β := β) (Real.sqrt t) q
    exact he.symm ▸ (h P hP _ (Real.sqrt_pos.mpr ht)).sub_const q

theorem Formula.classifies [CompactMarginals N β] (h : Formula N β)
    (hN : 4 ≤ N.val) (hβ : 0 < β) : ClassifiesPhases β (maximalPhase (N := N) hβ) := by
  let a : Fin N := ⟨0,by omega⟩
  let b : Fin N := ⟨1,by omega⟩
  let i : Fin N := ⟨2,by omega⟩
  let j : Fin N := ⟨3,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hm : HasMarks β i j := h.hasMarks hβ (show a ≠ b by simp [a,b]) hij
    (by simp [a,b,i]) (by simp [a,b,j])
  exact hm.classification hij (by omega) hβ

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
