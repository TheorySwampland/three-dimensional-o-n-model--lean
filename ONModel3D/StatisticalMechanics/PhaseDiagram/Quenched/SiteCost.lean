module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxSampling

/-! The per-site terms in continuity/quenched.md (2), lines 44–49.
Translating the spin and its mark together retains the conditional law
of the observed configuration in the marked reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {G : Spin N → ℝ} {F : Fin 3 → SpinConfiguration N → ℝ}

def reported (π : Site →+ T) (s : ℝ) (G : Spin N → ℝ) (F : Fin 3 → SpinConfiguration N → ℝ)
    (ω : T → Option (Fin 3)) (η : PeriodicConfig N T) : ℝ :=
  ∑ a, (s * G (η a) + ∑ j, if ω a = some j then F j (extendPeriod π (torusShift a η)) else 0)

theorem continuous_reported (π : Site →+ T) (s : ℝ) (hG : Continuous G)
    (hF : ∀ j, Continuous (F j)) (ω : T → Option (Fin 3)) :
    Continuous (reported π s G F ω) := by
  refine continuous_finsetSum _ fun a _ => ((hG.comp (continuous_apply a)).const_mul s).add
    (continuous_finsetSum _ fun j _ => ?_)
  by_cases h : ω a = some j
  · simp only [ite_eq_left h]
    exact (hF j).comp ((continuous_extendPeriod N π).comp (continuous_torusShift N a))
  · simp only [ite_eq_right h]
    exact continuous_const

namespace Perturbation

variable (P : Perturbation N) {s : ℝ}

theorem reported_mean (β : ℝ) (π : Site →+ T) (x : ℝ) (hs : Valid s P.c) (hs' : 0 < s)
    (hG : Continuous G) (hF : ∀ j, Continuous (F j)) :
    (∑ ω, mass s P.c ω * ∫ η, reported π s G F ω η ∂(P.law β π s x ω).toMeasure) /
      (s * Fintype.card T) =
      (∫ σ, G (σ 0) ∂(P.state β π hs x).toMeasure) + ∑ j, P.sample β π s x j (F j) := by
  let W (ω : T → Option (Fin 3)) (j : Fin 3) (η : PeriodicConfig N T) :=
    if ω 0 = some j then F j (extendPeriod π η) else 0
  let R (ω : T → Option (Fin 3)) (η : PeriodicConfig N T) := s * G (η 0) + ∑ j, W ω j η
  have hw (ω j) : Continuous (W ω j) := by
    by_cases he : ω 0 = some j
    · simpa only [W, ite_eq_left he, Function.comp_def] using
        (hF j).comp (continuous_extendPeriod N π)
    · simp only [W, ite_eq_right he]
      exact continuous_const
  have hg : Continuous fun η : PeriodicConfig N T => s * G (η 0) :=
    (hG.comp (continuous_apply 0)).const_mul _
  have hr (ω) : Continuous (R ω) := hg.add (continuous_finsetSum _ fun j _ => hw ω j)
  have ht (ω) (η) : reported π s G F ω η = ∑ a, R (markShift a ω) (torusShift a η) := by
    simp only [reported, R, W, markShift, torusShift, add_zero]
  have he : (∑ ω, mass s P.c ω * ∫ η, reported π s G F ω η ∂(P.law β π s x ω).toMeasure) =
      (Fintype.card T : ℝ) * ∑ ω, mass s P.c ω * ∫ η, R ω η ∂(P.law β π s x ω).toMeasure := by
    calc
      _ = ∑ a, ∑ ω, mass s P.c ω * ∫ η, R (markShift a ω) (torusShift a η)
          ∂(P.law β π s x ω).toMeasure := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp_rw [ht]
        rw [integral_finsetSum (f := fun a η => R (markShift a ω) (torusShift a η))
          _ (fun a _ => ((hr (markShift a ω)).comp
          (continuous_torusShift N a)).integrable_of_hasCompactSupport (.of_compactSpace _)),
          Finset.mul_sum]
      _ = _ := by
        simp_rw [P.joint_shift β π s x _ R hr]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hi (ω) : (∫ η, R ω η ∂(P.law β π s x ω).toMeasure) =
      s * (∫ η, G (η 0) ∂(P.law β π s x ω).toMeasure) +
        ∑ j, if ω 0 = some j then
          ∫ η, F j (extendPeriod π η) ∂(P.law β π s x ω).toMeasure else 0 := by
    unfold R
    rw [integral_add (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_finsetSum _ fun j _ => hw ω j).integrable_of_hasCompactSupport
        (.of_compactSpace _)), integral_const_mul,
      integral_finsetSum _ fun j _ => (hw ω j).integrable_of_hasCompactSupport (.of_compactSpace _)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    by_cases hj : ω 0 = some j <;> simp [W, hj]
  have hc : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [he, mul_comm s, mul_div_mul_left _ _ hc,
    P.integral_state β π hs x (F := fun σ => G (σ 0)) (hG.comp (continuous_apply 0))]
  simp only [hi, mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_div, extendPeriod, map_zero]
  congr 1
  · simp_rw [mul_left_comm (mass s P.c _) s]
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hs'.ne']
  · rw [Finset.sum_comm, Finset.sum_div]
    rfl

end Perturbation
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
