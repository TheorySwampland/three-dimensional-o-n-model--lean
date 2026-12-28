module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Freeze

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! The charged annuli give one uniform bound before integrating the
magnetic points. It applies at every cutoff including the initial scale. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ C L : ℝ} {n j k : ℕ}
  {v : Fin 3 → RealTest} {y : Config 2 n} {x : Point 2}


def CenterBound (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (n : ℕ)
    (v : Fin 3 → RealTest) (C : ℝ) : Prop :=
  ∀ (i : Fin n) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∀ d : ℝ, 0 < d → ∀ k, |center G l v k y| ≤ C * major Δ i d y

theorem center_bound (hc : G.IsConformal (fun _ => Δ)) (hC : 0 < C)
    (hb : EntryBound G Δ n C) (hh : ∀ b, HasCompactSupport ⇑(v b)) :
    ∃ A : ℝ, 0 < A ∧ CenterBound G Δ n v A := by
  obtain ⟨L,hL,hv⟩ := velocity_bound v
  obtain ⟨D,hD,hg⟩ := exists_gate_bound
  let U := volume.real (tsupport (strain v)) * (9 * L * C)
  let V := (n:ℝ) * ballMass * (81 * L * C)
  let W := (n:ℝ) * (36 * C * D * L * ballMass)
  have hp := ballMass_nonneg
  have hq : 0 ≤ volume.real (tsupport (strain v)) := measureReal_nonneg
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨max 1 (U + V * coefficient + W), one_pos.trans_le (le_max_left _ _),
    fun i l y hy d hd k => ?_⟩

  refine (estimate (F := fun m => center G l v m y) hU hV hW hy hd
    (hb.initial hc hC.le hv hL.le hh i l hy)
    (hb.shell hc hC.le hv hL.le hh i l hy)
    (fun _ _ hjk hy' => hb.finer hc hC.le hv hL.le hg hD.le hh i l hy' hjk) k).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (major_nonneg Δ i hd y)

theorem integral_exterior (hc : G.IsConformal (fun _ => Δ)) (f : Fin n → SpinTest 2)
    (hh : ∀ b, HasCompactSupport ⇑(v b)) (hy : Function.Injective y) (k : ℕ) :
    (∫ x, exteriorDensity G f (strain v) k (x,y)) =
      ∑ l : Fin n → Fin 2, center G l v k y * (∏ a, f a (y a) (l a)) := by
  have he (x : Point 2) : exteriorDensity G f (strain v) k (x,y) =
      ∑ l : Fin n → Fin 2, integrand G l v k y x * (∏ a, f a (y a) (l a)) := by
    simp only [exteriorDensity, spinTestDensity, Finset.mul_sum, integrand, cut, mul_assoc]
  simp only [he]
  rw [integral_finsetSum _ fun l _ => (integrand_integrable hc l hh hy k).mul_const _]
  exact Finset.sum_congr rfl fun l _ => integral_mul_const _ _

theorem outside (f : Fin n → SpinTest 2) (S : Fin n → Set (Point 2))
    (hf : ∀ a, tsupport ⇑(f a) ⊆ S a) (hy : y ∉ Set.univ.pi S)
    (l : Fin n → Fin 2) : (∏ a, f a (y a) (l a)) = 0 := by

  by_contra hn
  apply hy
  intro a _ha
  apply hf
  apply subset_tsupport
  intro h
  have hz := Finset.prod_ne_zero_iff.mp hn a (Finset.mem_univ a)
  rw [h] at hz
  exact hz rfl

theorem slice_le (hc : G.IsConformal (fun _ => Δ)) (hh : ∀ b, HasCompactSupport ⇑(v b))
    (hC : 0 < C) (hb : CenterBound G Δ n v C) (i : Fin n) (hy : Function.Injective y)
    {d R : ℝ} (hd : 0 < d) (f : Fin n → SpinTest 2)
    (hf : ∀ a x l, |f a x l| ≤ R) (S : Fin n → Set (Point 2))
    (hs : ∀ a, tsupport ⇑(f a) ⊆ S a) (k : ℕ) :
    ‖∫ x, exteriorDensity G f (strain v) k (x,y)‖ ≤
      (Set.univ.pi S).indicator
        (fun y => ((Fintype.card (Fin n → Fin 2):ℝ) * C * R^n) * major Δ i d y) y := by
  rw [integral_exterior hc f hh hy, Real.norm_eq_abs]
  by_cases h : y ∈ Set.univ.pi S
  · rw [Set.indicator_of_mem h]
    calc
      _ ≤ ∑ _l : Fin n → Fin 2, C * major Δ i d y * R^n := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, Finset.abs_prod]

        refine mul_le_mul (hb i l y hy d hd k) ?_
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hC.le (major_nonneg Δ i hd y))
        rw [← Fin.prod_const n R]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => hf a _ _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  rw [Set.indicator_of_notMem h]
  simp only [outside f S hs h, mul_zero, Finset.sum_const_zero, abs_zero, le_refl]

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
