module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Reflection
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.SignedMoment
import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import MaximalCorrelation.Axis

/-! The diagonal reflected pairing is a bounded positive Hankel form
for each real local observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open Finset MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2)
open Stress.Fixed.Gap.Report (Test)
open StatisticalMechanics.Stiffness.Isotropy (HankelForm)
open StatisticalMechanics.Stiffness.Continuity (pair_moments)

local notation "Ω" => SpinConfiguration 2

def reflectedPair (ν : ProbabilityMeasure Ω) (i : Fin 2) (s q : ℤ) (F G : Ω → ℝ) : ℝ :=
  ∫ σ, F σ * G (reflect i s q σ) ∂ν.toMeasure

theorem reflectedPair_bound {ν : ProbabilityMeasure Ω}
    (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) {F G : Ω → ℝ} {K L : ℝ}
    (hF : Test F K) (hG : Test G L) :
    |reflectedPair ν i s q F G| ≤ K*L :=
  (hF.mul ⟨hG.1.comp (reflect_preserving hr i hs q).measurable,fun σ => hG.2 (reflect i s q σ)⟩).mean _

private theorem moments_hankel (m : FiniteMeasure (Set.Icc (0:ℝ) 1)) (v : ℝ) :
    HankelForm (fun j => (∫ x, (x:ℝ)^j ∂m.toMeasure) + v^2) := by
  intro N c
  let X := Set.Icc (0:ℝ) 1
  have hp (n : ℕ) : Integrable (fun x : X => (x:ℝ)^n) m.toMeasure :=
    (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  let T (x : X) := ∑ j : Fin N, c j * (x:ℝ)^j.val
  calc
    0 ≤ (∫ x, T x * T x ∂m.toMeasure) + ((∑ j, c j)*v)^2 :=
      add_nonneg (integral_nonneg fun _ => mul_self_nonneg _) (sq_nonneg _)
    _ = _ := by
      have h (j k : Fin N) : Integrable
          (fun x : X => (c j*c k) * (x:ℝ)^(j.val+k.val)) m.toMeasure :=
        (hp _).const_mul _
      have ht (x : X) :
          T x * T x = ∑ j : Fin N, ∑ k : Fin N, (c j*c k) * (x:ℝ)^(j.val+k.val) := by
        unfold T
        rw [sum_mul_sum]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        rw [pow_add]
        ring
      simp_rw [ht]
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => h j k)]
      simp_rw [integral_finsetSum _ (fun k _ => h _ k),integral_const_mul]
      simp only [mul_add, sum_add_distrib]
      congr 1
      rw [mul_pow,pow_two (∑ j : Fin N, c j),sum_mul_sum]
      simp_rw [Finset.sum_mul]

/-- Nonnegative finite Hankel forms for the uncentered reflected
correlations at successive retreating mirror levels. -/
theorem reflected_hankel {ν : ProbabilityMeasure Ω}
    (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) {A : Set Site} (hA : A.Finite)
    (hside : A ⊆ {x | q ≤ height i s x}) {F : Ω → ℝ} (hF : IsLocalL2 ν.toMeasure A F) :
    HankelForm (fun j => reflectedPair ν i s (q-j) F F) := by
  let n := Normal.diag 0 i.succ (Fin.succ_ne_zero i).symm s hs
  let v := ∫ σ, F σ ∂ν.toMeasure
  obtain ⟨m,hm⟩ := pair_moments n hr hA hside hF
  have h (j : ℕ) : reflectedPair ν i s (q-j) F F = (∫ x, (x:ℝ)^j ∂m.toMeasure) + v^2 := by
    have hθ := reflect_preserving hr i hs (q-j)
    have hsame : (∫ σ, F (reflect i s (q-j) σ) ∂ν.toMeasure) = v := by
      rw [← integral_map hθ.aemeasurable hF.measurable.aestronglyMeasurable,hθ.map_eq]
    have he := hm j
    rw [Normal.pair, show n.mirror (q-j) = reflectSite i s (q-j) from Normal.diag_mirror ..] at he
    change _ = ProbabilityTheory.covariance F (F ∘ reflect i s (q-j)) ν.toMeasure at he
    rw [ProbabilityTheory.covariance_eq_sub hF.memLp (hF.memLp.comp_measurePreserving hθ)] at he
    change _ = reflectedPair ν i s (q-j) F F - v *
      (∫ σ, F (reflect i s (q-j) σ) ∂ν.toMeasure) at he
    rw [hsame] at he
    rw [he]
    ring
  simp_rw [h]
  exact moments_hankel m v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
