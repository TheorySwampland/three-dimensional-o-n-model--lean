module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Cut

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


/-! The absolute cost of each dyadic shell is bounded uniformly down to
the separation scale. The large-scale domain comes from the test support. -/

open Metric

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ C L : ℝ} {n j k : ℕ}
  {v : Fin 3 → RealTest} {y : Config 2 n} {x : Point 2}

theorem compact_integral {S : Set (Point 2)} {A : ℝ} {f : Point 2 → ℝ}
    (hS : IsCompact S) (h : ∀ x, |f x| ≤ A) (hz : ∀ x ∉ S, f x = 0) :
    |∫ x, f x| ≤ volume.real S * A := by
  have hi : Integrable (S.indicator (fun _ => A)) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact h x
    rw [Set.indicator_of_notMem hx, hz x hx, norm_zero]
  rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul]

def ballMass : ℝ := 8 * volume.real (ball (0 : Point 2) 1)

theorem ballMass_nonneg : 0 ≤ ballMass :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem volume_shell (k : ℕ) (p : Point 2) :
    volume.real (closedBall p (2 * width k)) = ballMass * width k ^ 3 := by
  have hr := width_pos k
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [Measure.addHaar_real_closedBall volume p (by positivity), hdim]
  unfold ballMass
  ring

theorem EntryBound.integrand_le (h : EntryBound G Δ n C) (hc : G.IsConformal (fun _ => Δ))
    (hC : 0 ≤ C) (hv : Velocity v L) (hL : 0 ≤ L) (i : Fin n) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (k : ℕ) (x : Point 2) :
    |integrand G l v k y x| ≤ 9 * L * C * envelope Δ i y / width k^3 := by
  have he := envelope_nonneg Δ i y
  have hw := width_pos k
  unfold integrand
  by_cases hx : cut k y x = 0
  · rw [hx,zero_mul,abs_zero]
    positivity
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_abs _ _ _)).trans
    (h.strain_le hc hv hL i l hy hw (width_le_one k) x (cut_away hx))

theorem EntryBound.initial (h : EntryBound G Δ n C) (hc : G.IsConformal (fun _ => Δ))
    (hC : 0 ≤ C) (hv : Velocity v L) (hL : 0 ≤ L) (hh : ∀ b, HasCompactSupport ⇑(v b))
    (i : Fin n) (l : Fin n → Fin 2) (hy : Function.Injective y) :
    |center G l v 0 y| ≤ (volume.real (tsupport (strain v)) * (9 * L * C)) * envelope Δ i y := by
  have hS : IsCompact (tsupport (strain v)) := (strain_isWindow hh).1
  refine (compact_integral hS (h.integrand_le hc hC hv hL i l hy 0)
    (fun _ hx => integrand_zero hc l hy _ hx)).trans_eq ?_
  simp [width,mul_assoc]

private theorem diff_support (l : Fin n → Fin 2) (v : Fin 3 → RealTest)
    (hx : x ∉ ⋃ a, closedBall (y a) (2 * width k)) :

    integrand G l v (k+1) y x - integrand G l v k y x = 0 := by
  have hm (a : Fin n) : 2 * width k ≤ dist x (y a) :=
    le_of_not_ge fun h => hx (Set.mem_iUnion.mpr ⟨a,mem_closedBall.mpr h⟩)
  have hm' (a : Fin n) : 2 * width (k+1) ≤ dist x (y a) :=
    (mul_le_mul_of_nonneg_left (width_antitone (Nat.le_succ k)) (by norm_num)).trans (hm a)
  rw [integrand, integrand, cut_far hm', cut_far hm, sub_self]

theorem EntryBound.shell (h : EntryBound G Δ n C) (hc : G.IsConformal (fun _ => Δ))
    (hC : 0 ≤ C) (hv : Velocity v L) (hL : 0 ≤ L) (hh : ∀ b, HasCompactSupport ⇑(v b))
    (i : Fin n) (l : Fin n → Fin 2) (hy : Function.Injective y) (k : ℕ) :
    |center G l v (k+1) y - center G l v k y| ≤
      (n * ballMass * (81 * L * C)) * envelope Δ i y := by
  have hw := width_pos k
  have he := envelope_nonneg Δ i y
  let S := ⋃ a, closedBall (y a) (2 * width k)
  have hS : IsCompact S := isCompact_iUnion fun _ => isCompact_closedBall _ _
  have hb : volume.real S ≤ n * ballMass * width k ^ 3 := by
    refine (measureReal_iUnion_fintype_le (fun a => closedBall (y a) (2*width k))).trans_eq ?_
    simp only [volume_shell, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]

  have hdiff (x : Point 2) :
      |integrand G l v (k+1) y x - integrand G l v k y x| ≤
        81 * L * C * envelope Δ i y / width k ^ 3 := by
    refine (abs_sub _ _).trans ((add_le_add
      (h.integrand_le hc hC hv hL i l hy (k+1) x)
      (h.integrand_le hc hC hv hL i l hy k x)).trans_eq ?_)
    rw [width_step]
    ring
  rw [center,center,← integral_sub (integrand_integrable hc l hh hy _)
    (integrand_integrable hc l hh hy _)]
  refine (compact_integral hS hdiff (fun _ hx => diff_support l v hx)).trans
    ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_)
  field_simp

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
